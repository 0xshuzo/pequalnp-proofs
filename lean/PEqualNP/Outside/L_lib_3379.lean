import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3379_aux

private abbrev Col := Fin 3
private def path {n : ℕ} (P : Equiv.Perm (Fin n)) (c : Fin n  →  Col) :=
  ∀ i j : Fin n, i.val+1=j.val  →  c (P i)  ≠  c (P j)

private def chain {α : Type} (c : α  →  Col) (L : List α) :=
  L.IsChain (fun x y => c x  ≠  c y)

private theorem flat_part {α β : Type} {f : α → List β} {L : List α} {a : α} (h : a∈L) :
    ∃ S T, L.flatMap f=S++f a++T := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨[],L.flatMap f,by simp⟩
    · obtain ⟨S,T,he⟩ := ih h
      exact ⟨f x++S,T,by simp [he,List.append_assoc]⟩

private theorem part_chain {α : Type} {c : α  →  Col} {S L T : List α}
    (h : chain c (S++L++T)) : chain c L := by
  unfold chain at *
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro a b U V he
  exact List.isChain_iff_forall_rel_of_append_cons_cons.mp h
    (l₁:=S++U) (l₂:=V++T) (by simp [he,List.append_assoc])

private theorem flat_chain {α β : Type} {f : α  →  List β} {c : β  →  Col} {L : List α} {a : α}
    (h : a∈L) (hL : chain c (L.flatMap f)) : chain c (f a) := by
  obtain ⟨S,T,he⟩ := flat_part (f:=f) h
  exact part_chain (he ▸ hL)

private theorem keyed_nodup {α β : Type} (κ : α → Option β) (f : β → List α)
    (hn : ∀ b, (f b).Nodup) (hk : ∀ b, ∀ x∈f b, κ x=some b) (L : List β) (hL : L.Nodup) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => simp
  | cons b T ih =>
    rw [List.flatMap_cons]
    obtain ⟨hb,hT⟩ := List.nodup_cons.mp hL
    refine (hn _).append (ih hT) (List.disjoint_left.mpr ?_)
    intro x hx hx'
    obtain ⟨t,ht,he⟩ := List.mem_flatMap.mp hx'
    exact hb ((Option.some.inj ((hk b x hx).symm.trans (hk t x he))).symm ▸ ht)

private def gap (a b : Col) : Col := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

private theorem gap_ok : ∀ a b, gap a b ≠ a ∧ gap a b ≠ b := by decide +kernel

private theorem copy_forced : ∀ p r t s q : Col,
    p ≠ r  →  r ≠ t  →  t ≠ s  →  s ≠ q  →  p ≠ s  →  s ≠ r  →  r ≠ q  →  q=p ∧ t=p := by decide +kernel

private theorem palette_ne : ∀ p : Col, p ≠ p+1 ∧ p+1 ≠ p ∧ p ≠ p+2 ∧
    p+2 ≠ p ∧ p+1 ≠ p+2 ∧ p+2 ≠ p+1 := by decide +kernel


abbrev Edge := ℕ × ℕ
def pairList : ℕ  →  List Edge
  | 0 => []
  | n+1 => (List.range n).map (fun j => (0,j+1)) ++ (pairList n).map (fun p => (p.1+1,p.2+1))

lemma pairList_len (n : ℕ) : (pairList n).length = n.choose 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pairList,List.length_append,List.length_map,List.length_range,ih,Nat.choose_succ_succ,Nat.choose_one_right]

def rowStart : ℕ  →  ℕ  →  ℕ
  | _,0 => 0
  | 0,_+1 => 0
  | n+1,u+1 => n+rowStart n u

lemma rowStart_formula {n u : ℕ} (hu : u ≤ n) :
    2*rowStart n u=u*(2*n-u-1) := by
  induction n generalizing u with
  | zero =>
    have h : u=0 := by omega
    subst u
    rfl
  | succ n ih =>
    cases u with
    | zero => simp [rowStart]
    | succ u =>
      have h : u ≤ n := by omega
      by_cases hz : n=0
      · subst n
        have e : u=0 := by omega
        subst u
        decide
      · have hs : 1 ≤ 2*n-u := by omega
        have he₁ : 2*(n+1)-(u+1)-1=2*n-u := by omega
        let t := 2*n-u-1
        have he₂ : 2*n-u=t+1 := (Nat.sub_add_cancel hs).symm
        have he : t+u+1=2*n := by dsimp [t]; omega
        rw [rowStart,Nat.mul_add,ih h,he₁,he₂]
        change 2*n+u*t=(u+1)*(t+1)
        rw [← he]
        ring

lemma index_as_start {n u : ℕ} (hu : u ≤ n) :
    u*(2*n-u-1)/2=rowStart n u := by
  rw [← rowStart_formula hu,Nat.mul_div_cancel_left _ (by decide)]

lemma pairList_index {n u v : ℕ} (h : u < v) (hn : v < n) :
    (pairList n)[rowStart n u+(v-u-1)]?=some (u,v) := by
  induction n generalizing u v with
  | zero => omega
  | succ n ih =>
    cases u with
    | zero =>
      have hv : v-1 < n := by omega
      rw [show rowStart (n+1) 0+(v-0-1)=v-1 by simp [rowStart]]
      have ha : v-1 < ((List.range n).map (fun j => (0,j+1))).length := by simpa using hv
      rw [pairList,List.getElem?_append_left ha,List.getElem?_map,List.getElem?_range hv]
      simp [rowStart,hv,show v-1+1=v by omega]
    | succ u =>
      have Hr := ih (u := u) (v := v-1) (by omega) (by omega)
      have E : rowStart (n+1) (u+1)+(v-(u+1)-1)=n+(rowStart n u+(v-1-u-1)) := by rw [rowStart]; omega
      have ha : ((List.range n).map (fun j => (0,j+1))).length  ≤  n+(rowStart n u+(v-1-u-1)) := by simp
      rw [E,pairList,List.getElem?_append_right ha,List.length_map,List.length_range,
        Nat.add_sub_cancel_left,List.getElem?_map,Hr]
      simp [show v-1+1=v by omega]

lemma pairList_wf (n : ℕ) {a : Edge} (ha : a∈pairList n) : a.1 < a.2 ∧ a.2 < n := by
  induction n generalizing a with
  | zero => simp [pairList] at ha
  | succ n ih =>
    rw [pairList,List.mem_append] at ha
    rcases ha with ha|ha
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      have h := List.mem_range.mp hj
      simp
      omega
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact ⟨Nat.add_lt_add_right (ih hb).1 _,Nat.add_lt_add_right (ih hb).2 _⟩

def activeEdges (n : ℕ) (bits : List Bool) : List Edge :=
  ((pairList n).zip bits).filterMap (fun uv => if uv.2 then some uv.1 else none)

lemma zip_slot {α β : Type} (a : List α) (b : List β) (i : ℕ) (x : α) (y : β) :
    (a.zip b)[i]?=some (x,y) ↔ a[i]?=some x ∧ b[i]?=some y := by
  induction i generalizing a b with
  | zero => cases a <;> cases b <;> simp
  | succ i ih => cases a <;> cases b <;> simp [ih]

lemma pairList_nd (n : ℕ) : (pairList n).Nodup := by
  induction n with
  | zero => simp [pairList]
  | succ n ih =>
    rw [pairList,List.nodup_append]
    refine ⟨List.nodup_range.map (fun a b h => by have e : a+1=b+1 := congrArg Prod.snd h; omega),
      ih.map (fun a b h => by
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
        exact Prod.ext (Nat.add_right_cancel h₁) (Nat.add_right_cancel h₂)),?_⟩
    intro x hx y hy h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hy
    have e : (0:ℕ)=p.1+1 := congrArg Prod.fst h
    omega

lemma active_len {n : ℕ} {bits : List Bool} (h : bits.length=n.choose 2) :
    (activeEdges n bits).length=bits.count true := by
  have aux (s : List Edge) (t : List Bool) (h : s.length=t.length) :
      ((s.zip t).filterMap (fun uv => if uv.2 then some uv.1 else none)).length=t.count true := by
    induction s generalizing t with
    | nil =>
      cases t
      · rfl
      · simp at h
    | cons a s ih =>
      cases t with
      | nil => simp at h
      | cons b t =>
        have hh : s.length=t.length := by simpa only [List.length_cons,Nat.add_right_cancel_iff] using h
        cases b <;> simp [ih t hh]
  exact aux _ _ ((pairList_len n).trans h.symm)

lemma active_wf (n : ℕ) (bits : List Bool) {a : Edge} (ha : a∈activeEdges n bits) :
    a.1 < a.2 ∧ a.2 < n := by
  obtain ⟨⟨uv,b⟩,h₀,h₁⟩ := List.mem_filterMap.mp ha
  cases b
  · simp at h₁
  · have e : uv=a := by simpa using h₁
    subst uv
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h₀
    have hh := List.getElem?_eq_some_iff.mpr ⟨hi,he⟩
    exact pairList_wf n (List.mem_of_getElem? ((zip_slot _ _ i a true).mp hh).1)

lemma active_contains {n : ℕ} {bits : List Bool} {u v : ℕ}
    (hu : u < v) (hv : v < n) (h : bits.getD (u*(2*n-u-1)/2+(v-u-1)) false=true) :
    (u,v)∈activeEdges n bits := by
  let i := rowStart n u+(v-u-1)
  have he := pairList_index hu hv
  have hBits : bits[i]?=some true := by
    rw [index_as_start (hu.le.trans hv.le)] at h
    change bits[i]?.getD false=true at h
    cases H : bits[i]? <;> simp_all
  have pair : ((pairList n).zip bits)[i]?=some ((u,v),true) := by
    exact (zip_slot _ _ _ _ _).mpr ⟨he,hBits⟩
  have hm : ((u,v),true)∈(pairList n).zip bits := List.mem_of_getElem? pair
  exact List.mem_filterMap.mpr ⟨((u,v),true),hm,rfl⟩

lemma active_sound {n : ℕ} {bits : List Bool} {u v : ℕ} (h : (u,v)∈activeEdges n bits) :
    bits.getD (u*(2*n-u-1)/2+(v-u-1)) false=true := by
  have hw := active_wf n bits h
  obtain ⟨⟨p,b⟩,hm,he⟩ := List.mem_filterMap.mp h
  cases b
  · simp at he
  have e : p=(u,v) := by simpa using he
  subst p
  obtain ⟨i,hi,hp⟩ := List.mem_iff_getElem.mp hm
  have Hi : ((pairList n).zip bits)[i]?=some ((u,v),true) := List.getElem?_eq_some_iff.mpr ⟨hi,hp⟩
  obtain ⟨hp',hb⟩ := (zip_slot _ _ _ _ _).mp Hi
  have idx := pairList_index hw.1 hw.2
  obtain ⟨hi,ei⟩ := List.getElem?_eq_some_iff.mp hp'
  obtain ⟨hj,ej⟩ := List.getElem?_eq_some_iff.mp idx
  have e := (List.Nodup.getElem_inj_iff (pairList_nd n)).mp (ei.trans ej.symm)
  rw [index_as_start (hw.1.le.trans hw.2.le),← e,List.getD_eq_getElem?_getD,hb]
  rfl

def incidence (n : ℕ) (bits : List Bool) (j : Fin (activeEdges n bits).length) : Fin n × Fin n :=
  let p := (activeEdges n bits)[j.val]
  have h := active_wf n bits (List.getElem_mem j.isLt)
  (⟨p.1,h.1.trans h.2⟩,⟨p.2,h.2⟩)

abbrev Slot := Bool ⊕ ((Bool × Fin 3) ⊕ Fin 3)
abbrev V (e n : ℕ) := (Fin n × Fin 4) ⊕ (Fin e × Slot)
abbrev D (e : ℕ) := Fin e × Bool
abbrev Ends (e n : ℕ) := Fin e  →  Fin n × Fin n

def base (i : Fin n) (j : Fin 4) : V e n := .inl (i,j)
def edge (j : Fin e) (s : Slot) : V e n := .inr (j,s)
def tip (b : Bool) : Slot := .inl b
def hinge (b : Bool) (j : Fin 3) : Slot := .inr (.inl (b,j))
def capSlot (j : Fin 3) : Slot := .inr (.inr j)
def chosen (E : Ends e n) (d : D e) := if d.2 then (E d.1).2 else (E d.1).1

def ambient (e : ℕ) : List (D e) := (List.finRange e).flatMap (fun j => [(j,false),(j,true)])

lemma ambient_mem {d : D e} : d∈ambient e := by
  rcases d with ⟨j,b⟩
  apply List.mem_flatMap.mpr
  cases b <;> exact ⟨j,List.mem_finRange _,by simp⟩

lemma ambient_nd (e : ℕ) : (ambient e).Nodup := by
  apply keyed_nodup (fun (x : D e) => some x.1) _ _ _ _ (List.nodup_finRange _)
  · intro j; simp
  · intro j a ha
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> rfl

def nearby (E : Ends e n) (i : Fin n) : List (D e) :=
  (ambient e).filter (fun d => chosen E d=i)

lemma near_mem {E : Ends e n} {i : Fin n} {d : D e} : d∈nearby E i ↔ chosen E d=i := by
  simp [nearby,ambient_mem]

def fanLocal (blue b : Bool) : List Slot :=
  if blue then [hinge b 1,hinge b 0,hinge b 2] else [hinge b 0,tip b,hinge b 1,hinge b 2]

def tailLocal (blue : Bool) : List Slot :=
  if blue then [capSlot 0,tip false,tip true,capSlot 1,capSlot 2] else [capSlot 0,capSlot 1,capSlot 2]

def ownership (blue : Bool) : Slot  →  Option Bool
  | .inl b => if blue then none else some b
  | .inr (.inl (b,_)) => some b
  | .inr (.inr _) => none

lemma fan_nd0 : ∀ blue b, (fanLocal blue b).Nodup := by decide +kernel
lemma tail_nd0 : ∀ blue, (tailLocal blue).Nodup := by decide +kernel
lemma owner_fan : ∀ blue b s, s∈fanLocal blue b ↔ ownership blue s=some b := by decide +kernel
lemma owner_tail : ∀ blue s, s∈tailLocal blue ↔ ownership blue s=none := by decide +kernel

def fan (blue : Bool) (d : D e) : List (V e n) := (fanLocal blue d.2).map (edge d.1)
def tail (blue : Bool) (d : Fin e) : List (V e n) := (tailLocal blue).map (edge d)

def frame (E : Ends e n) (blue : Bool) (i : Fin n) : List (V e n) :=
  [base i 0,base i 1]++(nearby E i).flatMap (fan blue)++[base i 2,base i 3]

def route (E : Ends e n) (blue : Bool) : List (V e n) :=
  (List.finRange n).flatMap (frame E blue)++(List.finRange e).flatMap (tail blue)

def fanKey (blue : Bool) : V e n  →  Option (D e)
  | .inl _ => none
  | .inr (j,s) => (ownership blue s).map (fun b => (j,b))

def tailKey (blue : Bool) : V e n  →  Option (Fin e)
  | .inl _ => none
  | .inr (j,s) => if (ownership blue s).isNone then some j else none

def frameKey (E : Ends e n) (blue : Bool) : V e n  →  Option (Fin n)
  | .inl (i,_) => some i
  | x => (fanKey blue x).map (chosen E)

lemma edge_inj (j : Fin e) : Function.Injective (edge (n := n) j) :=
  fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)

lemma fan_keyed (blue : Bool) (a : D e) (x : V e n) : x∈fan blue a ↔ fanKey blue x=some a := by
  rcases a with ⟨j,b⟩
  rcases x with p|⟨k,s⟩
  · simp [fan,edge,fanKey]
  · simp only [fan,edge,fanKey,List.mem_map,Sum.inr.injEq,Prod.mk.injEq]
    rw [show (∃ a∈fanLocal blue b,j=k ∧ a=s) ↔ j=k ∧ s∈fanLocal blue b by aesop,owner_fan]
    cases h : ownership blue s <;> simp [h,eq_comm]

lemma tail_keyed (blue : Bool) (j : Fin e) (x : V e n) : x∈tail blue j ↔ tailKey blue x=some j := by
  rcases x with p|⟨k,s⟩
  · simp [tail,edge,tailKey]
  · simp only [tail,edge,tailKey,List.mem_map,Sum.inr.injEq,Prod.mk.injEq]
    rw [show (∃ a∈tailLocal blue,j=k ∧ a=s) ↔ j=k ∧ s∈tailLocal blue by aesop,owner_tail]
    cases h : ownership blue s <;> simp [h,eq_comm]

lemma frame_keyed (E : Ends e n) (blue : Bool) (i : Fin n) (x : V e n) :
    x∈frame E blue i ↔ frameKey E blue x=some i := by
  rcases x with ⟨j,k⟩|⟨j,s⟩
  · have fk : ∀ a : D e, (.inl (j,k) : V e n)∉fan blue a := by simp [fan_keyed,fanKey]
    have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by fin_cases k <;> decide
    rcases h with rfl|rfl|rfl|rfl <;> simp [frame,frameKey,base,List.mem_flatMap,fk,eq_comm]
  · simp only [frame,List.mem_append,List.mem_cons,List.not_mem_nil,base,reduceCtorEq,
      or_false,false_or,List.mem_flatMap,near_mem,fan_keyed,frameKey]
    cases h : fanKey blue (.inr (j,s)) <;> simp [h,eq_comm]

lemma frame_nd (E : Ends e n) (blue : Bool) (i : Fin n) : (frame E blue i).Nodup := by
  let F := (nearby E i).flatMap (fan (n := n) blue)
  have hf : F.Nodup := keyed_nodup (fanKey blue) (fan blue)
    (fun d => (fan_nd0 _ _).map (edge_inj _)) (fun d a h => (fan_keyed _ _ _).mp h) _
    ((ambient_nd _).filter _)
  have none (k : Fin 4) : base (e := e) i k∉F := by
    intro h
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
    have he : (none : Option (D e))=some j := (fan_keyed _ _ _).mp hj
    cases he
  change ([base i 0,base i 1]++F++[base i 2,base i 3]).Nodup
  refine (List.Nodup.append (by simp [base]) hf ?_).append (by simp [base]) ?_
  · intro x hx hy
    have he : x=base i 0 ∨ x=base i 1 := by simpa using hx
    rcases he with rfl|rfl <;> exact none _ hy
  · intro x hx hy
    have he : x=base i 2 ∨ x=base i 3 := by simpa using hy
    rcases he with rfl|rfl <;> rcases List.mem_append.mp hx with h|h
    · simpa [base] using h
    · exact none _ h
    · simpa [base] using h
    · exact none _ h

lemma route_nd (E : Ends e n) (blue : Bool) : (route E blue).Nodup := by
  have hR := keyed_nodup (frameKey E blue) (frame E blue) (frame_nd E blue)
    (fun b x hx => (frame_keyed E blue b x).mp hx) _ (List.nodup_finRange _)
  have hT := keyed_nodup (tailKey (e := e) (n := n) blue) (tail blue)
    (fun j => (tail_nd0 _).map (edge_inj j)) (fun j x hx => (tail_keyed _ _ _).mp hx) _
    (List.nodup_finRange _)
  refine hR.append hT ?_
  intro x hx hy
  obtain ⟨i,_,hI⟩ := List.mem_flatMap.mp hx
  obtain ⟨j,_,hJ⟩ := List.mem_flatMap.mp hy
  have hu := (frame_keyed E blue i x).mp hI
  have hv := (tail_keyed blue j x).mp hJ
  rcases x with p|⟨k,t⟩
  · cases hv
  · cases h : ownership blue t <;> simp [frameKey,fanKey,tailKey,h] at hu hv

lemma route_all (E : Ends e n) (blue : Bool) (x : V e n) : x∈route E blue := by
  apply List.mem_append.mpr
  rcases x with ⟨i,k⟩|⟨j,t⟩
  · exact Or.inl (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,(frame_keyed ..).mpr rfl⟩)
  · cases h : ownership blue t with
    | none => exact Or.inr (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,
        (tail_keyed ..).mpr (by simp [tailKey,h])⟩)
    | some b => exact Or.inl (List.mem_flatMap.mpr ⟨chosen E (j,b),List.mem_finRange _,
        (frame_keyed ..).mpr (by simp [frameKey,fanKey,h])⟩)

def slotVal : Slot  →  ℕ
  | .inl b => b.toNat
  | .inr (.inl (b,j)) => 2+3*b.toNat+j.val
  | .inr (.inr j) => 8+j.val

def slotCode : Slot ≃ Fin 11 :=
  ⟨fun s => ⟨slotVal s,by
      rcases s with b|⟨b,j⟩|j
      · cases b <;> decide
      · have := j.isLt
        cases b <;> simp [slotVal] <;> omega
      · have := j.isLt
        simp [slotVal]
        omega⟩,
    fun j => if h : j.val < 2 then .inl (j.val=1) else
      if h' : j.val < 8 then .inr (.inl (decide (5 ≤ j.val),⟨(j.val-2) % 3,by omega⟩))
      else .inr (.inr ⟨j.val-8,by have := j.isLt; omega⟩),
    by decide +kernel,
    by decide +kernel⟩

def number (x : V e n) : ℕ :=
  match x with
  | .inl (i,k) => 11*e+4*i.val+k.val
  | .inr (j,s) => 11*j.val+slotVal s

lemma number_lt (x : V e n) : number x < 11*e+4*n := by
  rcases x with ⟨i,k⟩|⟨j,s⟩
  · have := i.isLt
    have := k.isLt
    simp only [number]
    omega
  · have := j.isLt
    have hs : slotVal s < 11 := (slotCode s).isLt
    simp only [number]
    omega

lemma number_inj (e n : ℕ) : Function.Injective (number (e := e) (n := n)) := by
  rintro (⟨i,k⟩|⟨j,s⟩) (⟨a,b⟩|⟨a,t⟩) eq
  · have := i.isLt
    have := a.isLt
    have := k.isLt
    have := b.isLt
    simp only [number] at eq
    have h : i.val=a.val ∧ k.val=b.val := by omega
    exact congrArg Sum.inl (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  · have := a.isLt
    have hs : slotVal t < 11 := (slotCode t).isLt
    simp only [number] at eq
    omega
  · have := j.isLt
    have hs : slotVal s < 11 := (slotCode s).isLt
    simp only [number] at eq
    omega
  · have hs : slotVal s < 11 := (slotCode s).isLt
    have ht : slotVal t < 11 := (slotCode t).isLt
    simp only [number] at eq
    have he : j.val=a.val ∧ slotVal s=slotVal t := by omega
    exact congrArg Sum.inr (Prod.ext (Fin.ext he.1) (slotCode.injective (Fin.ext he.2)))

lemma number_cover (e n a : ℕ) (ha : a < 11*e+4*n) : ∃ x : V e n,number x=a := by
  by_cases h : a < 11*e
  · let s := slotCode.symm ⟨a % 11,by omega⟩
    have he : slotVal s=a % 11 := congrArg Fin.val (slotCode.apply_symm_apply _)
    exact ⟨.inr (⟨a/11,by omega⟩,s),by simp only [number,he]; omega⟩
  · let b := a-11*e
    exact ⟨.inl (⟨b/4,by dsimp [b]; omega⟩,⟨b % 4,by omega⟩),by simp only [number]; dsimp [b]; omega⟩

lemma format_order (E : Ends e n) (blue : Bool) :
    ((route E blue).map number).Perm (List.range (11*e+4*n)) := by
  apply (List.perm_ext_iff_of_nodup ((route_nd E blue).map (number_inj e n)) List.nodup_range).mpr
  intro a
  constructor
  · rintro h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (number_lt x)
  · intro h
    obtain ⟨x,rfl⟩ := number_cover e n _ (List.mem_range.mp h)
    exact List.mem_map.mpr ⟨x,route_all E blue _,rfl⟩

def terminal (blue : Bool) (L : List Col) (x : Col) : Prop :=
  L.IsChain (· ≠ ·) ∧ (blue=true  →  ∀ p∈L.getLast?,p ≠ x)

def tone (a b l stop : Col) : Fin 3  →  Col :=
  let h := gap l a
  let m := gap b h
  ![h,m,gap m stop]

def edgesColor (a b : Col) (c : Fin 3  →  Col) : Slot  →  Col
  | .inl flag => if flag then b else a
  | .inr (.inl (flag,j)) =>
    let p := if flag then b else a
    ![p+1,p+2,p] j
  | .inr (.inr j) => c j

def frameColor (a : Col) : Fin 4  →  Col := ![gap 1 a,a,gap a 1,1]

def paint (E : Ends e n) (c : Fin n  →  Col) (d : Fin e  →  Fin 3  →  Col) : V e n  →  Col
  | .inl (i,j) => frameColor (c i) j
  | .inr (i,s) => edgesColor (c (E i).1) (c (E i).2) (d i) s

def tailColors (E : Ends e n) (c : Fin n  →  Col) (d : Fin e  →  Fin 3  →  Col) (blue : Bool) (L : List (Fin e)) :=
  L.flatMap (fun j => (tail blue j).map (paint E c d))

lemma tail_cap (a b l stop : Col) (hne : a ≠ b) (blue : Bool) :
    let cs := (tailLocal blue).map (edgesColor a b (tone a b l stop))
    (l::cs).IsChain (· ≠ ·) ∧ (l::cs).getLast?=some (tone a b l stop 2) ∧
      tone a b l stop 2 ≠ stop := by
  have h₀ := gap_ok l a
  have h₁ := gap_ok b (gap l a)
  have h₂ := gap_ok (gap b (gap l a)) stop
  let u := gap l a
  let v := gap b u
  let w := gap v stop
  cases blue
  · change ([l,u,v,w] : List Col).IsChain (· ≠ ·) ∧ some w=some w ∧ w ≠ stop
    exact ⟨.cons_cons h₀.1.symm (.cons_cons h₁.2.symm (.cons_cons h₂.1.symm (.singleton _))),rfl,h₂.2⟩
  · change ([l,u,a,b,v,w] : List Col).IsChain (· ≠ ·) ∧ some w=some w ∧ w ≠ stop
    exact ⟨.cons_cons h₀.1.symm (.cons_cons h₀.2 (.cons_cons hne
      (.cons_cons h₁.1.symm (.cons_cons h₂.1.symm (.singleton _))))),rfl,h₂.2⟩

lemma last_cons {α : Type} (x : α) (L : List α) (h : L ≠ []) : (x::L).getLast?=L.getLast? := by
  simpa only [List.singleton_append] using List.getLast?_append_of_ne_nil [x] h

lemma run_caps (E : Ends e n) (c : Fin n  →  Col) (hc : ∀ j,c (E j).1 ≠ c (E j).2)
    (L : List (Fin e)) (hN : L.Nodup) (l stop : Col) (hne : l ≠ stop) :
    ∃ d : Fin e  →  Fin 3  →  Col, ∀ blue, terminal true (l::tailColors E c d blue L) stop := by
  classical
  induction L generalizing l with
  | nil =>
    exact ⟨fun _ _ => 0,fun blue => by simp [terminal,tailColors,hne]⟩
  | cons j L ih =>
    obtain ⟨hj,hL⟩ := List.nodup_cons.mp hN
    let a := c (E j).1
    let b := c (E j).2
    let t := tone a b l stop
    obtain ⟨d,hd⟩ := ih hL (t 2) (gap_ok _ _).2
    let δ := Function.update d j t
    refine ⟨δ,fun blue => ?_⟩
    have e : tailColors E c δ blue L=tailColors E c d blue L := by
      unfold tailColors
      apply List.flatMap_congr
      intro i hi
      have en : i ≠ j := fun e => hj (e ▸ hi)
      simp [tail,List.map_map,Function.comp_def,edge,paint,δ,Function.update_of_ne en]
    have hFirst : (tail blue j).map (paint E c δ)=(tailLocal blue).map (edgesColor a b t) := by
      simp [tail,List.map_map,Function.comp_def,edge,paint,δ,a,b]
    let cs := (tailLocal blue).map (edgesColor a b t)
    have hE : l::tailColors E c δ blue (j::L)=(l::cs)++tailColors E c d blue L := by
      simp only [tailColors,List.flatMap_cons,List.cons_append]
      rw [hFirst,show L.flatMap (fun i => List.map (paint E c δ) (tail blue i)) =
        tailColors E c d blue L from e]
      rfl
    have hf := tail_cap a b l stop (hc j) blue
    change (l::cs).IsChain (· ≠ ·) ∧ (l::cs).getLast?=some (t 2) ∧ t 2 ≠ stop at hf
    have hRest := hd blue
    rw [hE]
    unfold terminal at hRest ⊢
    refine ⟨List.IsChain.append hf.1 hRest.1.tail ?_,?_⟩
    · rw [hf.2.1]
      intro x hx y hy
      have ee : x=t 2 := (Option.some.inj hx).symm
      subst x
      exact hRest.1.rel_head? hy
    · intro _ x hx
      by_cases hT : tailColors E c d blue L=[]
      · rw [hT,List.append_nil,hf.2.1] at hx
        have ee : x=t 2 := (Option.some.inj hx).symm
        exact ee.symm ▸ hf.2.2
      · rw [List.getLast?_append_of_ne_nil _ hT] at hx
        apply hRest.2 rfl x
        simpa [last_cons _ _ hT] using hx

lemma paint_fan (E : Ends e n) (c : Fin n  →  Col) (d : Fin e  →  Fin 3  →  Col) (blue : Bool) (p : D e) :
    let a := c (chosen E p)
    (fan blue p).map (paint E c d)=if blue then [a+2,a+1,a] else [a+1,a,a+2,a] := by
  rcases p with ⟨j,b⟩
  cases blue <;> cases b <;> rfl

lemma fan_run (E : Ends e n) (c : Fin n  →  Col) (d : Fin e  →  Fin 3  →  Col) (blue : Bool)
    (L : List (D e)) (p : Col) (h : ∀ i∈L,c (chosen E i)=p) :
    (p::(L.flatMap (fan blue)).map (paint E c d)++[gap p 1,1]).IsChain (· ≠ ·) := by
  induction L with
  | nil =>
    exact .cons_cons (gap_ok p 1).1.symm (.cons_cons (gap_ok p 1).2 (.singleton _))
  | cons a L ih =>
    have h₁ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ha := h a (List.mem_cons_self ..)
    have hn := palette_ne p
    cases blue <;> simp only [List.flatMap_cons,List.map_append,paint_fan,ha,Bool.false_eq_true,if_false,if_true,
      List.cons_append,List.nil_append,List.append_assoc,List.isChain_cons_cons] <;> tauto

lemma frame_tones (E : Ends e n) (c : Fin n  →  Col) (d : Fin e  →  Fin 3  →  Col) (blue : Bool) (i : Fin n) :
    ∃ M : List Col, (frame E blue i).map (paint E c d)=gap 1 (c i)::M++[1] ∧
      (gap 1 (c i)::M++[1]).IsChain (· ≠ ·) := by
  let M := c i::((nearby E i).flatMap (fan blue)).map (paint E c d)++[gap (c i) 1]
  refine ⟨M,?_ ,?_⟩
  · simp [M,frame,List.cons_append,List.append_assoc,base,paint,frameColor]
  · have h := fan_run E c d blue (nearby E i) (c i) (fun j hj => congrArg c (near_mem.mp hj))
    exact .cons_cons (gap_ok 1 (c i)).2 (by simpa [M,List.cons_append,List.append_assoc] using h)

lemma attach_colors {α : Type} (f : α  →  List Col)
    (h : ∀ a, ∃ x : Col, ∃ M : List Col, x ≠ 1 ∧ f a=x::M++[1] ∧ (x::M++[1]).IsChain (· ≠ ·))
    (L : List α) (T : List Col) (hT : (1::T).IsChain (· ≠ ·)) :
    (1::L.flatMap f++T).IsChain (· ≠ ·) := by
  induction L with
  | nil => exact hT
  | cons a L ih =>
    obtain ⟨x,M,hx,hm,hc⟩ := h a
    simp only [List.flatMap_cons,hm,List.cons_append,List.append_assoc,List.singleton_append]
    exact .cons_cons hx.symm (List.isChain_cons_split.mpr ⟨hc,ih⟩)

lemma map_route_chain (E : Ends e n) (c : Fin n  →  Col) (d : Fin e  →  Fin 3  →  Col)
    (blue : Bool) (T : List Col) (hT : (1::T).IsChain (· ≠ ·)) :
    (((List.finRange n).flatMap (frame E blue)).map (paint E c d)++T).IsChain (· ≠ ·) := by
  rw [List.map_flatMap]
  exact (attach_colors _ (fun i => by
    obtain ⟨M,hM,hC⟩ := frame_tones E c d blue i
    exact ⟨_,M,(gap_ok 1 (c i)).1,hM,hC⟩) _ T hT).tail

lemma copy_out {e n : ℕ} (f : V e n  →  Col) (p : V e n) (L : List (D e))
    (hR : chain f (p::L.flatMap (fan false))) (hB : chain f (p::L.flatMap (fan true))) :
    ∀ d∈L, f (edge d.1 (tip d.2))=f p := by
  induction L generalizing p with
  | nil => simp
  | cons d L ih =>
    let r : V e n := edge d.1 (hinge d.2 0)
    let s : V e n := edge d.1 (hinge d.2 1)
    let q : V e n := edge d.1 (hinge d.2 2)
    let t : V e n := edge d.1 (tip d.2)
    change chain f (p::r::t::s::q::L.flatMap (fan false)) at hR
    change chain f (p::s::r::q::L.flatMap (fan true)) at hB
    simp only [chain,List.isChain_cons_cons] at hR hB
    change f p ≠ f r ∧ f r ≠ f t ∧ f t ≠ f s ∧ f s ≠ f q ∧ chain f (q::L.flatMap (fan false)) at hR
    change f p ≠ f s ∧ f s ≠ f r ∧ f r ≠ f q ∧ chain f (q::L.flatMap (fan true)) at hB
    have he := copy_forced (f p) (f r) (f t) (f s) (f q) hR.1 hR.2.1 hR.2.2.1 hR.2.2.2.1
      hB.1 hB.2.1 hB.2.2.1
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact he.2
    · exact (ih q hR.2.2.2.2 hB.2.2.2 _ ha).trans he.1

lemma frame_core (E : Ends e n) (blue : Bool) (f : V e n  →  Col) (i : Fin n)
    (h : chain f (route E blue)) :
    chain f (base i 1::(nearby E i).flatMap (fan blue)) := by
  have hF := flat_chain (f := frame E blue) (List.mem_finRange i) h.left_of_append
  exact part_chain (S := [base i 0]) (T := [base i 2,base i 3])
    (by simpa [frame,List.cons_append,List.append_assoc] using hF)

lemma extracted (E : Ends e n) (f : V e n  →  Col) (hA : chain f (route E false)) (hB : chain f (route E true))
    (j : Fin e) : f (base (E j).1 1) ≠ f (base (E j).2 1) := by
  have pinned (b : Bool) : f (edge j (tip b))=f (base (chosen E (j,b)) 1) :=
    copy_out f _ _ (frame_core E false f _ hA) (frame_core E true f _ hB) (j,b) (near_mem.mpr rfl)
  have hF := flat_chain (f := tail true) (List.mem_finRange j) hB.right_of_append
  have H := List.isChain_iff_getElem.mp hF 1 (by simp [tail,tailLocal])
  change f (edge j (tip false)) ≠ f (edge j (tip true)) at H
  simpa [pinned,chosen] using H

def proper (c : ℕ  →  Col) (l : List ℕ) (cyclic : Bool) :=
  (∀ i : ℕ, i+1 < l.length  →  c (l.getD i 0) ≠ c (l.getD (i+1) 0)) ∧
  (cyclic=true  →  c (l.getD (l.length-1) 0) ≠ c (l.getD 0 0))

lemma proper_chain (c : ℕ  →  Col) (l : List ℕ) (b : Bool) (hn : l ≠ []) :
    proper c l b ↔ chain c l ∧
      (b=true  →  ∀ a∈l.getLast?, ∀ b∈l.head?, c a ≠ c b) := by
  cases l with
  | nil => exact (hn rfl).elim
  | cons head t =>
    unfold proper chain
    rw [List.isChain_iff_getElem]
    have h₀ : 0 < (head::t).length := by simp
    have hL : (head::t).length-1 < (head::t).length := by omega
    rw [List.getLast?_eq_getElem?,List.head?_eq_getElem?]
    simp only [List.getElem?_eq_getElem hL,List.getElem?_eq_getElem h₀,Option.mem_some,forall_eq]
    constructor
    · rintro ⟨h,hC⟩
      refine ⟨fun i hi => ?_,fun eq => ?_⟩
      · simpa only [List.getD_eq_getElem _ _ (by omega : i < (head::t).length),List.getD_eq_getElem _ _ hi] using h i hi
      · simpa [List.getD_eq_getElem _ _ hL,List.getD_eq_getElem _ _ h₀] using hC eq
    · rintro ⟨h,hC⟩
      refine ⟨fun i hi => ?_,fun eq => ?_⟩
      · simpa only [List.getD_eq_getElem _ _ (by omega : i < (head::t).length),List.getD_eq_getElem _ _ hi] using h i hi
      · simpa [List.getD_eq_getElem _ _ hL,List.getD_eq_getElem _ _ h₀] using hC eq

lemma plane_bounds (E : Ends e n) (c : Fin n  →  Col) (d : Fin e  →  Fin 3  →  Col) (b : Bool) (hn : 0 < n) :
    let A := ((List.finRange n).flatMap (frame E b)).map (paint E c d)
    A.head?=some (gap 1 (c ⟨0,hn⟩)) ∧ A.getLast?=some (1:Col) := by
  let i : Fin n := ⟨0,hn⟩
  let j : Fin n := ⟨n-1,by omega⟩
  let F := (fun i : Fin n => (frame E b i).map (paint E c d))
  intro A
  change _ ∧ _
  have eq : A=(List.finRange n).flatMap F := by
    dsimp [A,F]
    rw [List.map_flatMap]
  have nl (i : Fin n) : F i ≠ [] := by
    obtain ⟨M,hM,h⟩ := frame_tones E c d b i
    rw [show F i=_ from hM]
    simp
  have hH : (List.finRange n).head?=some i := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp [hn])]
    simp [i]
  have hT : (List.finRange n).getLast?=some j := by
    rw [List.getLast?_eq_getElem?]
    have hJ : (List.finRange n).length-1 < (List.finRange n).length := by simp; omega
    rw [List.getElem?_eq_getElem hJ]
    simp [j]
  rw [eq]
  constructor
  · cases hx : List.finRange n with
    | nil => simp [hx] at hH
    | cons k L =>
      have he : k=i := by simpa [hx] using hH
      subst k
      rw [List.flatMap_cons,List.head?_append_of_ne_nil _ (nl i)]
      obtain ⟨M,hM,_⟩ := frame_tones E c d b i
      simp [show F i=_ from hM,i]
  · have ne : List.finRange n ≠ [] := by
      intro h
      have eq := congrArg List.length h
      simp at eq
      omega
    have hL := List.dropLast_append_getLast ne (l := List.finRange n)
    have he : (List.finRange n).getLast ne=j := by simpa [List.getLast?_eq_some_getLast ne] using hT
    rw [he] at hL
    conv_lhs => rw [← hL]
    rw [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.getLast?_append_of_ne_nil _ (nl j)]
    obtain ⟨M,hM,_⟩ := frame_tones E c d b j
    rw [show F j=_ from hM]
    change (gap 1 (c j)::(M++[1])).getLast?=some 1
    rw [last_cons _ _ (by simp),List.getLast?_append_of_ne_nil _ (by simp)]
    rfl

lemma painted_routes (E : Ends e n) (c : Fin n  →  Col) (hc : ∀ j,c (E j).1 ≠ c (E j).2) (hn : 0 < n) :
    ∃ f : V e n  →  Col, ∀ b,
      chain f (route E b) ∧ ∀ a∈(route E b).getLast?, ∀ v∈(route E b).head?, f a ≠ f v := by
  let stop := gap 1 (c ⟨0,hn⟩)
  have hS : (1:Col) ≠ stop := (gap_ok _ _).1.symm
  obtain ⟨d,hd⟩ := run_caps E c hc (List.finRange e) (List.nodup_finRange _) 1 stop hS
  let f := paint E c d
  refine ⟨f,fun b => ?_⟩
  have hb := hd b
  let A := ((List.finRange n).flatMap (frame E b)).map f
  let B := tailColors E c d b (List.finRange e)
  have eq : (route E b).map f=A++B := by simp [route,tailColors,A,B,f,List.map_flatMap]
  have hBounds := plane_bounds E c d b hn
  change A.head?=some stop ∧ A.getLast?=some 1 at hBounds
  have hne : A ≠ [] := fun h => by simp [h] at hBounds
  have hLast : ∀ x∈(A++B).getLast?, x ≠ stop := by
    intro x hx
    by_cases h : B=[]
    · rw [h,List.append_nil,hBounds.2] at hx
      have h : x=1 := (Option.some.inj hx).symm
      exact h ▸ hS
    · have hL : (1::B).getLast?=B.getLast? := last_cons _ _ h
      rw [List.getLast?_append_of_ne_nil _ h,← hL] at hx
      exact hb.2 rfl x hx
  have hcA : (A++B).IsChain (· ≠ ·) := map_route_chain E c d b B hb.1
  refine ⟨(List.isChain_map f).mp (eq.symm ▸ hcA),?_⟩
  intro a ha u hu
  have hl : f a∈((route E b).map f).getLast? := by simpa using Option.mem_map_of_mem f ha
  have hh : f u∈((route E b).map f).head? := by simpa using Option.mem_map_of_mem f hu
  rw [eq,List.head?_append_of_ne_nil _ hne,hBounds.1] at hh
  rw [eq] at hl
  have hu' : f u=stop := (Option.some.inj hh).symm
  exact hu'.symm ▸ hLast (f a) hl

def orders (n : ℕ) (x : List Bool) : List ℕ × List ℕ :=
  ((route (incidence n x) false).map number,(route (incidence n x) true).map number)

def old (n : ℕ) (x : List Bool) :=
  ∃ c : Fin n → Col, ∀ u v : Fin n,u < v  → 
    x.getD (u.val*(2*n-u.val-1)/2+(v.val-u.val-1)) false=true  →  c u ≠ c v

lemma pure_reduction (n : ℕ) (x : List Bool) (hn : 0 < n) (hx : x.length=n.choose 2) :
    let P := orders n x
    let N := 11*x.count true+4*n
    P.1.Perm (List.range N) ∧ P.2.Perm (List.range N) ∧
      ∀ b : Bool, old n x ↔ ∃ c : ℕ → Col, proper c P.1 b ∧ proper c P.2 b := by
  classical
  intro P N
  let E := incidence n x
  have len := active_len hx
  have nonempty (b : Bool) : (route E b).map number ≠ [] := by
    have h : number (base (e := (activeEdges n x).length) ⟨0,hn⟩ 0)∈(route E b).map number :=
      List.mem_map.mpr ⟨_,route_all E b _,rfl⟩
    intro e
    rw [e] at h
    exact List.not_mem_nil h
  have fmt (b : Bool) : ((route E b).map number).Perm (List.range N) := by
    have eq : 11*(activeEdges n x).length+4*n=N := by dsimp [N]; rw [len]
    exact eq ▸ format_order E b
  refine ⟨fmt false,fmt true,fun b => ?_⟩
  constructor
  · rintro ⟨c,hc⟩
    have h (i : Fin (activeEdges n x).length) : c (E i).1 ≠ c (E i).2 := by
      have hm := List.getElem_mem (l := activeEdges n x) i.isLt
      have hW := active_wf n x hm
      exact hc _ _ hW.1 (active_sound hm)
    obtain ⟨col,hCol⟩ := painted_routes E c h hn
    let g (a : ℕ) := if h : ∃ z : V (activeEdges n x).length n,number z=a then col (Classical.choose h) else 0
    have gEq (z : V (activeEdges n x).length n) : g (number z)=col z := by
      have he : ∃ t : V (activeEdges n x).length n,number t=number z := ⟨z,rfl⟩
      unfold g
      rw [dif_pos he,number_inj _ _ (Classical.choose_spec he)]
    have pr (p : Bool) : proper g ((route E p).map number) b := by
      apply (proper_chain g _ b (nonempty p)).mpr
      refine ⟨(List.isChain_map number).mpr ((hCol p).1.imp (fun a u hu => by simpa [gEq] using hu)),?_⟩
      intro _ a ha u hu
      rw [List.getLast?_map,Option.mem_map] at ha
      rw [List.head?_map,Option.mem_map] at hu
      obtain ⟨z,hz,rfl⟩ := ha
      obtain ⟨w,hw,rfl⟩ := hu
      simpa [gEq] using (hCol p).2 z hz w hw
    exact ⟨g,pr false,pr true⟩
  · rintro ⟨c,hA,hB⟩
    let co (u : V (activeEdges n x).length n) := c (number u)
    have h₁ : chain co (route E false) := (List.isChain_map number).mp ((proper_chain c _ b (nonempty false)).mp hA).1
    have h₂ : chain co (route E true) := (List.isChain_map number).mp ((proper_chain c _ b (nonempty true)).mp hB).1
    refine ⟨fun i => co (base i 1),fun u v hu hv => ?_⟩
    have H := active_contains hu v.isLt hv
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp H
    have eq : E ⟨j,hj⟩=(u,v) := Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
    exact (congrArg (fun p : Fin n×Fin n => co (base p.1 1) ≠ co (base p.2 1)) eq) ▸ extracted E co h₁ h₂ ⟨j,hj⟩



namespace StackCode

open Turing StateTransition
open Turing.TM2

abbrev Store (r : ℕ) := Fin r  →  List Bool
abbrev Temp := Option Bool
abbrev StackAlphabet (r : ℕ) := fun _ : Fin r => Bool

inductive Edit (r : ℕ) where
  | nop
  | put (i : Fin r) (b : Bool)
  | cut (i : Fin r)
  | copyOne (i j : Fin r)
  | moveOne (i j : Fin r)

def Edit.run {r : ℕ} (m : Store r) : Edit r  →  Store r
  | .nop => m
  | .put i b => Function.update m i (b::m i)
  | .cut i => Function.update m i (m i).tail
  | .copyOne i j => Function.update m j ((m i).headD false::m j)
  | .moveOne i j =>
    let m' := Function.update m i (m i).tail
    Function.update m' j ((m i).headD false::m' j)

inductive Test (r : ℕ) where
  | present (i : Fin r)
  | high (i : Fin r)

def Test.run {r : ℕ} (m : Store r) : Test r  →  Bool
  | .present i => (m i).head?.isSome
  | .high i => (m i).headD false

def jump {r : ℕ} {L : Type} (l : Option L) : Stmt (StackAlphabet r) L Temp :=
  .load (fun _ => none) (match l with | some a => .goto (fun _ => a) | none => .halt)

def applyEdit {r : ℕ} {L : Type} (e : Edit r) (l : Option L) : Stmt (StackAlphabet r) L Temp :=
  match e with
  | .nop => jump l
  | .put i b => .push i (fun _ => b) (jump l)
  | .cut i => .pop i (fun _ _ => none) (jump l)
  | .copyOne i j => .peek i (fun _ b => b) (.push j (fun b => b.getD false) (jump l))
  | .moveOne i j => .pop i (fun _ b => b) (.push j (fun b => b.getD false) (jump l))

def applyTest {r : ℕ} {L : Type} (e : Test r) (yes no : Option L) : Stmt (StackAlphabet r) L Temp :=
  match e with
  | .present i => .peek i (fun _ b => b) (.branch Option.isSome (jump yes) (jump no))
  | .high i => .peek i (fun _ b => b) (.branch (fun b => b.getD false) (jump yes) (jump no))

def cfg {r : ℕ} {L : Type} (l : Option L) (m : Store r) : Cfg (StackAlphabet r) L Temp :=
  ⟨l,none,m⟩

lemma jump_eval {r : ℕ} {L : Type} (l : Option L) (m : Store r) (q : Temp) :
    stepAux (jump l) q m=cfg l m := by cases l <;> rfl

lemma apply_edit_eval {r : ℕ} {L : Type} (e : Edit r) (l : Option L) (m : Store r) :
    stepAux (applyEdit e l) none m=cfg l (e.run m) := by
  cases e <;> simp [applyEdit,Edit.run,jump_eval,List.headD_eq_head?_getD]

lemma apply_test_eval {r : ℕ} {L : Type} (e : Test r) (yes no : Option L) (m : Store r) :
    stepAux (applyTest e yes no) none m=cfg (if e.run m then yes else no) m := by
  cases e <;> rename_i i <;> cases h : (m i).head? <;>
    simp [applyTest,Test.run,jump_eval,h,List.headD_eq_head?_getD] <;> split <;> simp_all

inductive Command (r : ℕ) where
  | edit (a : Edit r)
  | seq (a b : Command r)
  | choose (t : Test r) (a b : Command r)
  | loop (t : Test r) (body : Command r)

def Address {r : ℕ} : Command r  →  Type
  | .edit _ => Unit
  | .seq a b => Address a ⊕ Address b
  | .choose _ a b => Unit ⊕ (Address a ⊕ Address b)
  | .loop _ c => Unit ⊕ Address c

noncomputable def addrFin {r : ℕ} (c : Command r) : Fintype (Address c) := by
  induction c with
  | edit => exact inferInstanceAs (Fintype Unit)
  | seq a b i j =>
    letI := i; letI := j
    exact inferInstanceAs (Fintype (Address a ⊕ Address b))
  | choose t a b i j =>
    letI := i; letI := j
    exact inferInstanceAs (Fintype (Unit ⊕ (Address a ⊕ Address b)))
  | loop t a i =>
    letI := i
    exact inferInstanceAs (Fintype (Unit ⊕ Address a))

def entry {r : ℕ} : (c : Command r)  →  Address c
  | .edit _ => ()
  | .seq a _ => .inl (entry a)
  | .choose _ _ _ => .inl ()
  | .loop _ _ => .inl ()

def compile {r : ℕ} {L : Type} :
    (c : Command r)  →  (Address c  →  L)  →  Option L  →  Address c  →  Stmt (StackAlphabet r) L Temp
  | .edit e,_,exit,_ => applyEdit e exit
  | .seq a b,f,exit,.inl x => compile a (f ∘ Sum.inl) (some (f (.inr (entry b)))) x
  | .seq a b,f,exit,.inr x => compile b (f ∘ Sum.inr) exit x
  | .choose t a b,f,_,.inl _ => applyTest t (some (f (.inr (.inl (entry a))))) (some (f (.inr (.inr (entry b)))))
  | .choose _ a b,f,exit,.inr (.inl x) => compile a (fun x => f (.inr (.inl x))) exit x
  | .choose _ a b,f,exit,.inr (.inr x) => compile b (fun x => f (.inr (.inr x))) exit x
  | .loop t b,f,exit,.inl _ => applyTest t (some (f (.inr (entry b)))) exit
  | .loop _ b,f,_,.inr x => compile b (f ∘ Sum.inr) (some (f (.inl ()))) x

inductive Run {r : ℕ} : Command r  →  Store r  →  Store r  →  ℕ  →  Prop where
  | one (m : Store r) (e : Edit r) : Run (.edit e) m (e.run m) 1
  | together {a b x y z ta tb} : Run a x y ta  →  Run b y z tb  →  Run (.seq a b) x z (tb+ta)
  | yes {t a b x y s} : t.run x=true  →  Run a x y s  →  Run (.choose t a b) x y (s+1)
  | no {t a b x y s} : t.run x=false  →  Run b x y s  →  Run (.choose t a b) x y (s+1)
  | halt {t body x} : t.run x=false  →  Run (.loop t body) x x 1
  | again {t body x y z ta tb} : t.run x=true  →  Run body x y ta  →  Run (.loop t body) y z tb  → 
      Run (.loop t body) x z (tb+(ta+1))

lemma step_from_compile {r : ℕ} {L : Type} (P : L  →  Stmt (StackAlphabet r) L Temp)
    (l : L) (m : Store r) (q : Stmt (StackAlphabet r) L Temp) (h : P l=q) (next : Option L) (m' : Store r)
    (he : stepAux q none m=cfg next m') : step P (cfg (some l) m)=some (cfg next m') := by
  change some (stepAux (P l) none m)=_
  rw [h,he]

def timed_one {α : Type} {P : α  →  Option α} {a b : α} (h : P a=some b) : EvalsToInTime P a (some b) 1 :=
  ⟨⟨1,h⟩,le_rfl⟩

lemma compile_run {r : ℕ} {c : Command r} {x y : Store r} {t : ℕ} (hr : Run c x y t)
    {L : Type} (P : L  →  Stmt (StackAlphabet r) L Temp) (f : Address c  →  L) (exit : Option L)
    (h : ∀ a, P (f a)=compile c f exit a) :
    Nonempty (EvalsToInTime (step P) (cfg (some (f (entry c))) x) (some (cfg exit y)) t) := by
  induction hr generalizing L with
  | one m a =>
    exact ⟨timed_one (step_from_compile P _ _ _ (h ()) _ _ (apply_edit_eval a exit m))⟩
  | @together a b x y z ta tb ha hb hA hB =>
    obtain ⟨H⟩ := hA P (f ∘ Sum.inl) (some (f (.inr (entry b)))) (fun x => h (.inl x))
    obtain ⟨I⟩ := hB P (f ∘ Sum.inr) exit (fun x => h (.inr x))
    exact ⟨EvalsToInTime.trans _ _ _ _ _ _ H I⟩
  | @yes t a b x y s he hA ih =>
    obtain ⟨H⟩ := ih P (fun x => f (.inr (.inl x))) exit (fun x => h (.inr (.inl x)))
    have hFirst := apply_test_eval t (some (f (.inr (.inl (entry a))))) (some (f (.inr (.inr (entry b))))) x
    rw [if_pos he] at hFirst
    have e := step_from_compile P (f (.inl ())) x _ (h (.inl ())) _ _ hFirst
    exact ⟨EvalsToInTime.trans _ _ _ _ _ _ (timed_one e) H⟩
  | @no t a b x y s he hB ih =>
    obtain ⟨H⟩ := ih P (fun x => f (.inr (.inr x))) exit (fun x => h (.inr (.inr x)))
    have hFirst := apply_test_eval t (some (f (.inr (.inl (entry a))))) (some (f (.inr (.inr (entry b))))) x
    rw [if_neg (fun e => Bool.noConfusion (he.symm.trans e))] at hFirst
    have e := step_from_compile P (f (.inl ())) x _ (h (.inl ())) _ _ hFirst
    exact ⟨EvalsToInTime.trans _ _ _ _ _ _ (timed_one e) H⟩
  | @halt t body x he =>
    have hf := apply_test_eval t (some (f (.inr (entry body)))) exit x
    rw [if_neg (fun e => Bool.noConfusion (he.symm.trans e))] at hf
    exact ⟨timed_one (step_from_compile P (f (.inl ())) x _ (h (.inl ())) _ _ hf)⟩
  | @again t body x y z ta tb he hA hB iA iB =>
    obtain ⟨H⟩ := iA P (f ∘ Sum.inr) (some (f (.inl ()))) (fun x => h (.inr x))
    obtain ⟨I⟩ := iB P f exit h
    have hf := apply_test_eval t (some (f (.inr (entry body)))) exit x
    rw [if_pos he] at hf
    have e := step_from_compile P (f (.inl ())) x _ (h (.inl ())) _ _ hf
    exact ⟨EvalsToInTime.trans _ _ _ _ _ _
      (EvalsToInTime.trans _ _ _ _ _ _ (timed_one e) H) I⟩

noncomputable def machine {r : ℕ} (c : Command r) (input output : Fin r) : FinTM2 :=
  { K := Fin r
    k₀ := input
    k₁ := output
    Γ := StackAlphabet r
    Λ := Address c
    main := entry c
    ΛFin := addrFin c
    σ := Temp
    initialState := none
    m := compile c id none }

def loadStore {r : ℕ} (input : Fin r) (data : List Bool) : Store r :=
  fun j => if j=input then data else []

lemma run_in_time {r : ℕ} (c : Command r) (input output : Fin r) (s t : List Bool) (cost : ℕ)
    (h : Run c (loadStore input s) (loadStore output t) cost) :
    Nonempty (TM2OutputsInTime (machine c input output) s (some t) cost) := by
  obtain ⟨H⟩ := compile_run h (compile c id none) id none (fun _ => rfl)
  exact ⟨H⟩

noncomputable def pack {r : ℕ} (c : Command r) (inp out : Fin r) {α β : Type}
    (encode : α  →  List Bool) (decode : β  →  List Bool) (f : α  →  β)
    (time : Polynomial ℕ) (h : ∀ a, ∃ cost  ≤  time.eval (encode a).length,
      Run c (loadStore inp (encode a)) (loadStore out (decode (f a))) cost) :
    Turing.TM2ComputableInPolyTime encode decode f where
  tm := machine c inp out
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := time
  outputsFun a := by
    let k := Classical.choose (h a)
    have hk := (Classical.choose_spec (h a)).1
    have hR := (Classical.choose_spec (h a)).2
    have H := Classical.choice (run_in_time c inp out _ _ k hR)
    have h₁ : List.map (Equiv.refl Bool).symm.invFun (encode a)=encode a := by simp
    change TM2OutputsInTime (machine c inp out) (List.map id (encode a)) (some (List.map id (decode (f a)))) _
    simp only [List.map_id_fun]
    exact ⟨H.toEvalsTo,H.steps_le_m.trans hk⟩


def Bounded {r : ℕ} (p : Command r) (x y : Store r) (k : ℕ) := ∃ t ≤ k, Run p x y t

namespace Bounded

lemma one (m : Store r) (a : Edit r) : Bounded (.edit a) m (a.run m) 1 := ⟨1,le_rfl,.one _ _⟩

lemma weaken {p : Command r} {a b : Store r} {j k : ℕ} (h : Bounded p a b j) (hle : j ≤ k) :
    Bounded p a b k := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨t,ht.trans hle,h⟩

lemma seq {p q : Command r} {a b c : Store r} {u v : ℕ} (h : Bounded p a b u) (h' : Bounded q b c v) :
    Bounded (.seq p q) a c (u+v) := by
  obtain ⟨t,ht,hr⟩ := h
  obtain ⟨s,hs,hr'⟩ := h'
  exact ⟨s+t,by omega,.together hr hr'⟩

lemma yes {t : Test r} {p q : Command r} {a b : Store r} {n : ℕ}
    (ht : t.run a=true) (h : Bounded p a b n) : Bounded (.choose t p q) a b (n+1) := by
  obtain ⟨s,hs,hr⟩ := h
  exact ⟨s+1,by omega,.yes ht hr⟩

lemma no {t : Test r} {p q : Command r} {a b : Store r} {n : ℕ}
    (ht : t.run a=false) (h : Bounded q a b n) : Bounded (.choose t p q) a b (n+1) := by
  obtain ⟨s,hs,hr⟩ := h
  exact ⟨s+1,by omega,.no ht hr⟩

lemma stop {t : Test r} {p : Command r} {a : Store r} (ht : t.run a=false) :
    Bounded (.loop t p) a a 1 := ⟨1,le_rfl,.halt ht⟩

lemma loop {t : Test r} {p : Command r} {a b c : Store r} {u v : ℕ}
    (ht : t.run a=true) (h : Bounded p a b u) (h' : Bounded (.loop t p) b c v) :
    Bounded (.loop t p) a c (u+v+1) := by
  obtain ⟨t',ht',hr⟩ := h
  obtain ⟨s,hs,hr'⟩ := h'
  exact ⟨s+(t'+1),by omega,.again ht hr hr'⟩

end Bounded

def block {r : ℕ} : List (Command r)  →  Command r
  | [] => .edit .nop
  | a::l => .seq a (block l)

def cutAll (i : Fin r) : Command r := .loop (.present i) (.edit (.cut i))

def pushBits {r : ℕ} (i : Fin r) (s : List Bool) : Command r :=
  block (s.map (fun b => .edit (.put i b)))

def moveAll {r : ℕ} (i j : Fin r) : Command r := .loop (.present i) (.edit (.moveOne i j))

def emptyAt {r : ℕ} (m : Store r) (i : Fin r) : Store r := Function.update m i []

lemma update_over {α β : Type} [DecidableEq α] (f : α  →  β) (i : α) (x y : β) :
    Function.update (Function.update f i x) i y=Function.update f i y := by
  funext j
  by_cases h : j=i <;> simp [h,Function.update_of_ne]

lemma update_cross {α β : Type} [DecidableEq α] (f : α  →  β) (i j : α) (x y : β) (h : i ≠ j) :
    Function.update (Function.update f i x) j y=Function.update (Function.update f j y) i x := by
  funext k
  by_cases h₀ : k=i <;> by_cases h₁ : k=j <;>
    simp_all [Function.update_of_ne]

lemma clear_spec {r : ℕ} (i : Fin r) (m : Store r) :
    Bounded (cutAll i) m (emptyAt m i) (2*(m i).length+1) := by
  have go (s : List Bool) (m : Store r) (eq : m i=s) :
      Bounded (cutAll i) m (emptyAt m i) (2*s.length+1) := by
    induction s generalizing m with
    | nil =>
      have hM : emptyAt m i=m := by ext j; by_cases h : j=i <;> simp [emptyAt,h,eq,Function.update_of_ne]
      rw [hM]
      exact Bounded.stop (by simp [Test.run,eq])
    | cons b s ih =>
      let q := Function.update m i s
      have h₁ : Bounded (.edit (.cut i)) m q 1 := by simpa [Edit.run,eq,q] using Bounded.one m (.cut i)
      have he : emptyAt q i=emptyAt m i := update_over _ _ _ _
      have h₂ := ih q (Function.update_self _ _ _)
      rw [he] at h₂
      have hT : (Test.present i).run m=true := by simp [Test.run,eq]
      have h := Bounded.loop hT h₁ h₂
      exact h.weaken (by simp only [List.length_cons,Nat.mul_add]; omega)
  exact go _ _ rfl

lemma move_spec {r : ℕ} (i j : Fin r) (hij : i ≠ j) (m : Store r) :
    Bounded (moveAll i j) m (Function.update (emptyAt m i) j ((m i).reverse++m j)) (2*(m i).length+1) := by
  have go (s : List Bool) (m : Store r) (eq : m i=s) :
      Bounded (moveAll i j) m (Function.update (emptyAt m i) j (s.reverse++m j)) (2*s.length+1) := by
    induction s generalizing m with
    | nil =>
      have hM : emptyAt m i=m := by ext j; by_cases h : j=i <;> simp [emptyAt,h,eq,Function.update_of_ne]
      have hE : Function.update m j (m j)=m := by
        funext k
        by_cases h : k=j <;> simp [h,Function.update_of_ne]
      simp only [List.reverse_nil,List.nil_append,hM,hE]
      exact Bounded.stop (by simp [Test.run,eq])
    | cons b s ih =>
      let q := Function.update (Function.update m i s) j (b::m j)
      have h₁ : Bounded (.edit (.moveOne i j)) m q 1 := by
        simpa [Edit.run,eq,q,Function.update_of_ne hij.symm] using Bounded.one m (.moveOne i j)
      have qI : q i=s := by simp [q,Function.update_of_ne hij]
      have qJ : q j=b::m j := by simp [q]
      have he : Function.update (emptyAt q i) j (s.reverse++q j)=
          Function.update (emptyAt m i) j ((b::s).reverse++m j) := by
        rw [qJ,List.reverse_cons,List.append_assoc,List.singleton_append]
        change Function.update (Function.update (Function.update (Function.update m i s) j (b::m j)) i [])
            j (s.reverse++b::m j)=_
        rw [update_cross _ _ _ _ _ hij.symm,update_over,update_over]
        rfl
      have h₂ := ih q qI
      rw [he] at h₂
      have hT : (Test.present i).run m=true := by simp [Test.run,eq]
      have h := Bounded.loop hT h₁ h₂
      exact h.weaken (by simp only [List.length_cons,Nat.mul_add]; omega)
  exact go _ _ rfl

def copyAll {r : ℕ} (i j t : Fin r) : Command r :=
  .seq (moveAll i t) (.loop (.present t) (.seq (.edit (.copyOne t j)) (.edit (.moveOne t i))))

lemma copy_spec {r : ℕ} (i j t : Fin r) (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (m : Store r) (hEmpty : m t=[]) :
    Bounded (copyAll i j t) m (Function.update m j (m i++m j)) (5*(m i).length+2) := by
  let q := Function.update (emptyAt m i) t (m i).reverse
  have h₁ : Bounded (moveAll i t) m q (2*(m i).length+1) := by
    simpa [q,hEmpty] using move_spec i t hit m
  let step := Command.seq (.edit (.copyOne t j)) (.edit (.moveOne t i))
  have go (s : List Bool) (m : Store r) (he : m t=s) :
      Bounded (.loop (.present t) step) m
        (Function.update (Function.update (emptyAt m t) j (s.reverse++m j)) i (s.reverse++m i))
        (3*s.length+1) := by
    induction s generalizing m with
    | nil =>
      have hE : emptyAt m t=m := by ext k; by_cases h : k=t <;> simp [emptyAt,h,he,Function.update_of_ne]
      have he' (k : Fin r) : Function.update m k (m k)=m := by
        ext v
        by_cases h : v=k <;> simp [h,Function.update_of_ne]
      simp only [List.reverse_nil,List.nil_append,hE,he']
      exact Bounded.stop (by simp [Test.run,he])
    | cons b s ih =>
      let p := Function.update m j (b::m j)
      let z := Function.update (Function.update p t s) i (b::m i)
      have hp : Bounded (.edit (.copyOne t j)) m p 1 := by
        simpa [Edit.run,he,p] using Bounded.one m (.copyOne t j)
      have hz : Bounded (.edit (.moveOne t i)) p z 1 := by
        have hh : p t=b::s := by simp [p,Function.update_of_ne hjt.symm,he]
        simpa [Edit.run,z,hh,p,Function.update_of_ne hit,Function.update_of_ne hij]
          using Bounded.one p (.moveOne t i)
      have zt : z t=s := by simp [z,Function.update_of_ne hit.symm]
      have zi : z i=b::m i := by simp [z]
      have zj : z j=b::m j := by simp [z,p,Function.update_of_ne hij.symm,Function.update_of_ne hjt]
      have hR := ih z zt
      have eq : Function.update (Function.update (emptyAt z t) j (s.reverse++z j)) i (s.reverse++z i)=
          Function.update (Function.update (emptyAt m t) j ((b::s).reverse++m j)) i ((b::s).reverse++m i) := by
        rw [zi,zj,List.reverse_cons,List.append_assoc,List.append_assoc,List.singleton_append,List.singleton_append]
        funext k
        by_cases ki : k=i
        · subst k; simp
        · by_cases kj : k=j
          · subst k; simp [Function.update_of_ne hij.symm]
          · by_cases kt : k=t
            · subst k; simp [emptyAt,Function.update_of_ne hit.symm,Function.update_of_ne hjt.symm]
            · simp [z,p,emptyAt,Function.update_of_ne ki,Function.update_of_ne kj,Function.update_of_ne kt]
      rw [eq] at hR
      have hT : (Test.present t).run m=true := by simp [Test.run,he]
      have h := Bounded.loop hT (Bounded.seq hp hz) hR
      exact h.weaken (by simp only [List.length_cons,Nat.mul_add]; omega)
  have qt : q t=(m i).reverse := by simp [q]
  have h₂ := go (m i).reverse q qt
  have he : Function.update (Function.update (emptyAt q t) j ((m i).reverse.reverse++q j)) i
       ((m i).reverse.reverse++q i)=Function.update m j (m i++m j) := by
    rw [List.reverse_reverse]
    have qi : q i=[] := by simp [q,emptyAt,Function.update_of_ne hit]
    have qj : q j=m j := by simp [q,emptyAt,Function.update_of_ne hjt,Function.update_of_ne hij.symm]
    rw [qi,qj,List.append_nil]
    funext k
    by_cases ki : k=i <;> by_cases kj : k=j <;> by_cases kt : k=t <;>
      simp_all [q,emptyAt,Function.update_of_ne]
  rw [he,List.length_reverse] at h₂
  exact (Bounded.seq h₁ h₂).weaken (by omega)

def unary (n : ℕ) : List Bool := List.replicate n true

lemma unary_len (n : ℕ) : (unary n).length=n := by simp [unary]
lemma unary_succ (n : ℕ) : unary (n+1)=true::unary n := rfl
lemma unary_add (m n : ℕ) : unary (m+n)=unary m++unary n := List.replicate_add m n true
lemma unary_rev (n : ℕ) : (unary n).reverse=unary n := by simp [unary]

lemma unary_seen {r : ℕ} (i : Fin r) (m : Store r) {n : ℕ} (h : m i=unary n) :
    (Test.present i).run m=decide (0 < n) := by
  rw [Test.run,h]
  cases n with
  | zero => rfl
  | succ n => rw [unary_succ]; simp

def store3 {r : ℕ} (m : Store r) (i j a : Fin r) (u v w : List Bool) : Store r :=
  Function.update (Function.update (Function.update m i u) j v) a w

lemma store3_congr {r : ℕ} (m m' : Store r) (i j a : Fin r) (h : ∀ x, x ≠ i  →  x ≠ j  →  x ≠ a  →  m x=m' x)
    (u v w : List Bool) : store3 m i j a u v w=store3 m' i j a u v w := by
  funext x
  by_cases hA : x=a
  · subst x; simp [store3]
  · by_cases hJ : x=j
    · subst x; simp [store3,Function.update_of_ne hA]
    · by_cases hI : x=i
      · subst x; simp [store3,Function.update_of_ne hA,Function.update_of_ne hJ]
      · simp [store3,Function.update_of_ne hA,Function.update_of_ne hJ,Function.update_of_ne hI,h _ hI hJ hA]

lemma equal_overrides {r : ℕ} (m m' : Store r) (i j a : Fin r)
    (h : m a=[] ∨ m' a=[]) (u v w : List Bool)
    (e : ∀ x, x ≠ i  →  x ≠ j  →  x ≠ a  →  m x=m' x) :
    store3 m i j a u v w=store3 m' i j a u v w :=
  store3_congr m m' i j a e u v w

def halveStep {r : ℕ} (i h b : Fin r) : Command r :=
  .seq (.edit (.cut i)) (.choose (.present i)
    (.seq (.edit (.cut i)) (.edit (.put h true)))
    (.edit (.put b true)))

def halves {r : ℕ} (i h b : Fin r) : Command r :=
  .loop (.present i) (halveStep i h b)

lemma half_run {r : ℕ} (i h b : Fin r) (ih : i ≠ h) (ib : i ≠ b) (hb : h ≠ b)
    (m : Store r) (n a : ℕ) (hi : m i=unary n) (hH : m h=unary a) (hB : m b=[]) :
    Bounded (halves i h b) m
      (store3 m i h b [] (unary (a+n/2)) (unary (n % 2))) (4*n+1) := by
  induction n using Nat.strong_induction_on generalizing m a with
  | ind n rec =>
    have mD (i : Fin r) : Function.update m i (m i)=m := by
      funext k
      by_cases h : k=i <;> simp [h,Function.update_of_ne]
    cases n with
    | zero =>
      have e : store3 m i h b [] (unary (a+0/2)) (unary (0 % 2))=m := by
        unfold store3
        rw [← show m i=[] from hi,mD,← show m h=unary (a+0/2) from hH,mD,
          ← show m b=unary (0 % 2) from hB,mD]
      rw [e]
      exact Bounded.stop (by simp [Test.run,hi,unary])
    | succ n =>
      let M₁ := Function.update m i (unary n)
      have h₁ : Bounded (.edit (.cut i)) m M₁ 1 := by
        simpa [Edit.run,hi,unary_succ,M₁] using Bounded.one m (.cut i)
      have hI : M₁ i=unary n := Function.update_self _ _ _
      have mP : (Test.present i).run m=true := by rw [unary_seen i m hi]; simp
      cases n with
      | zero =>
        let M₂ := Function.update M₁ b [true]
        have e : M₁ b=[] := by simp [M₁,Function.update_of_ne ib.symm,hB]
        have h₂ : Bounded (.edit (.put b true)) M₁ M₂ 1 := by
          simpa [Edit.run,e,M₂] using Bounded.one M₁ (.put b true)
        have N : (Test.present i).run M₁=false := by simp [Test.run,hI,unary]
        have h3 : Bounded (halveStep i h b) m M₂ 3 := Bounded.seq h₁ (Bounded.no N h₂)
        have hStop : (Test.present i).run M₂=false := by
          simp [M₂,Test.run,Function.update_of_ne ib,hI,unary]
        have eq : M₂=store3 m i h b [] (unary (a+1/2)) (unary (1 % 2)) := by
          have he : Function.update M₁ h (m h)=M₁ := by
            funext k
            by_cases hk : k=h
            · simp [hk,M₁,Function.update_of_ne ih.symm]
            · simp [Function.update_of_ne hk]
          dsimp only [M₂,store3,M₁]
          rw [show a+1/2=a by omega,← hH,show unary (1 % 2)=[true] by rfl]
          exact congrArg (fun w => Function.update w b [true]) he.symm
        rw [← eq]
        exact (Bounded.loop mP h3 (Bounded.stop hStop)).weaken (by decide)
      | succ n =>
        let M₂ := Function.update M₁ i (unary n)
        let M₃ := Function.update M₂ h (unary (a+1))
        have h₂ : Bounded (.edit (.cut i)) M₁ M₂ 1 := by
          simpa [Edit.run,hI,unary_succ,M₂] using Bounded.one M₁ (.cut i)
        have mH : M₂ h=unary a := by simp [M₂,M₁,Function.update_of_ne ih.symm,hH]
        have h₃ : Bounded (.edit (.put h true)) M₂ M₃ 1 := by
          simpa [Edit.run,mH,unary_succ,M₃] using Bounded.one M₂ (.put h true)
        have tP : (Test.present i).run M₁=true := by simp [Test.run,hI,unary_succ]
        have h4 : Bounded (halveStep i h b) m M₃ 4 := Bounded.seq h₁ (Bounded.yes tP (Bounded.seq h₂ h₃))
        have mI : M₃ i=unary n := by simp [M₃,M₂,Function.update_of_ne ih]
        have mH : M₃ h=unary (a+1) := Function.update_self _ _ _
        have mB : M₃ b=[] := by simp [M₃,M₂,M₁,Function.update_of_ne hb.symm,Function.update_of_ne ib.symm,hB]
        have h5 := rec n (by omega) M₃ (a+1) mI mH mB
        have eq : store3 M₃ i h b [] (unary (a+1+n/2)) (unary (n % 2))=
            store3 m i h b [] (unary (a+(n+1+1)/2)) (unary ((n+1+1) % 2)) := by
          rw [show a+(n+1+1)/2=a+1+n/2 by omega,show (n+1+1) % 2=n % 2 by omega]
          exact store3_congr _ _ _ _ _ (fun x xi xh _ => by simp [M₃,M₂,M₁,Function.update_of_ne xi,Function.update_of_ne xh]) _ _ _
        rw [eq] at h5
        exact (Bounded.loop mP h4 h5).weaken (by omega)

structure Four (r : ℕ) where
  a : Fin r
  h : Fin r
  b : Fin r
  o : Fin r
  ah : a ≠ h
  ab : a ≠ b
  ao : a ≠ o
  hb : h ≠ b
  ho : h ≠ o
  bo : b ≠ o

namespace Four

def emitBit (s : Four r) : Command r :=
  .seq (.edit (.put s.o true)) (.choose (.present s.b)
    (.seq (.edit (.put s.o true)) (.edit (.cut s.b))) (.edit (.put s.o false)))

lemma emit_bit_run (s : Four r) (m : Store r) (b : Bool) (hb : m s.b=unary b.toNat) :
    Bounded s.emitBit m (Function.update (Function.update m s.b []) s.o (b::true::m s.o)) 4 := by
  let a := Function.update m s.o (true::m s.o)
  have hA : Bounded (.edit (.put s.o true)) m a 1 := Bounded.one m _
  have ab : a s.b=unary b.toNat := by simp [a,Function.update_of_ne s.bo,hb]
  have ao : a s.o=true::m s.o := Function.update_self _ _ _
  cases b
  · have ht : (Test.present s.b).run a=false := by simp [Test.run,ab,unary]
    have hB : Bounded (.edit (.put s.o false)) a
        (Function.update m s.o (false::true::m s.o)) 1 := by
      have h := Bounded.one a (.put s.o false)
      simpa [Edit.run,ao,a,update_over] using h
    have hE : Function.update m s.b []=m := by
      funext i
      by_cases hi : i=s.b
      · subst i; simp [hb,unary]
      · simp [Function.update_of_ne hi]
    rw [hE]
    exact (hA.seq (Bounded.no ht hB)).weaken (by decide)
  · let c := Function.update m s.o (true::true::m s.o)
    have ht : (Test.present s.b).run a=true := by simp [Test.run,ab,unary]
    have hB : Bounded (.edit (.put s.o true)) a c 1 := by
      simpa [Edit.run,ao,a,c,update_over] using Bounded.one a (.put s.o true)
    have cB : c s.b=[true] := by simp [c,Function.update_of_ne s.bo,hb,unary]
    have hC : Bounded (.edit (.cut s.b)) c
        (Function.update (Function.update m s.b []) s.o (true::true::m s.o)) 1 := by
      simpa [Edit.run,cB,c,update_cross _ _ _ _ _ s.bo.symm] using Bounded.one c (.cut s.b)
    exact hA.seq (Bounded.yes ht (hB.seq hC))

def digit (s : Four r) : Command r :=
  .seq (halves s.a s.h s.b) (.seq s.emitBit (moveAll s.h s.a))

def outUpdate (s : Four r) (m : Store r) (n : ℕ) (w : List Bool) : Store r :=
  Function.update (Function.update m s.a (unary n)) s.o w

lemma digit_run (s : Four r) (m : Store r) (n : ℕ) (ha : m s.a=unary n) (hh : m s.h=[]) (hb : m s.b=[]) :
    Bounded s.digit m (s.outUpdate m (n/2) ((decide (n % 2=1))::true::m s.o)) (5*n+6) := by
  let odd : Bool := decide (n % 2=1)
  let P : Store r := store3 m s.a s.h s.b [] (unary (n/2)) (unary (n % 2))
  have hA : Bounded (halves s.a s.h s.b) m P (4*n+1) := by
    simpa only [P,zero_add] using half_run _ _ _ s.ah s.ab s.hb _ _ 0 ha hh hb
  have ph : P s.h=unary (n/2) := by simp [P,store3,Function.update_of_ne s.hb]
  have pa : P s.a=[] := by simp [P,store3,Function.update_of_ne s.ah,Function.update_of_ne s.ab]
  have po : P s.o=m s.o := by
    simp [P,store3,Function.update_of_ne s.ao.symm,Function.update_of_ne s.ho.symm,Function.update_of_ne s.bo.symm]
  have pb : P s.b=unary odd.toNat := by
    dsimp [P,store3]
    rw [Function.update_self]
    congr 1
    by_cases hn : n % 2=1
    · simp [odd,hn]
    · have e : n % 2=0 := by omega
      simp [odd,hn,e]
  let Q := Function.update (Function.update P s.b []) s.o (odd::true::m s.o)
  have hB : Bounded s.emitBit P Q 4 := by simpa only [Q,po] using s.emit_bit_run P odd pb
  have qh : Q s.h=unary (n/2) := by simp [Q,Function.update_of_ne s.hb,Function.update_of_ne s.ho,ph]
  have qa : Q s.a=[] := by simp [Q,Function.update_of_ne s.ab,Function.update_of_ne s.ao,pa]
  have hC : Bounded (moveAll s.h s.a) Q (s.outUpdate m (n/2) (odd::true::m s.o)) (2*(n/2)+1) := by
    have h := move_spec s.h s.a s.ah.symm Q
    rw [qh,qa,unary_len,unary_rev,List.append_nil] at h
    have he : Function.update (emptyAt Q s.h) s.a (unary (n/2))=
        s.outUpdate m (n/2) (odd::true::m s.o) := by
      funext i
      by_cases hi : i=s.a
      · subst i; simp [outUpdate,Function.update_of_ne s.ao]
      · by_cases hj : i=s.h
        · subst i; simp [emptyAt,outUpdate,Function.update_of_ne s.ah.symm,Function.update_of_ne s.ho,hh]
        · by_cases hk : i=s.b
          · subst i; simp [emptyAt,Q,outUpdate,Function.update_of_ne s.ab.symm,Function.update_of_ne s.hb.symm,
              Function.update_of_ne s.bo,hb]
          · by_cases hl : i=s.o
            · subst i; simp [emptyAt,Q,outUpdate,Function.update_of_ne s.ao.symm,Function.update_of_ne s.ho.symm]
            · simp [emptyAt,Q,P,store3,outUpdate,Function.update_of_ne hi,Function.update_of_ne hj,
                Function.update_of_ne hk,Function.update_of_ne hl]
    rwa [he] at h
  exact (Bounded.seq hA (Bounded.seq hB hC)).weaken (by omega)

def digits (s : Four r) : Command r := .loop (.present s.a) s.digit

def bitPart (n : ℕ) : List Bool := n.bits.flatMap (fun b => [true,b])

lemma bitPart_next {n : ℕ} (h : 0 < n) :
    bitPart n=[true,decide (n % 2=1)]++bitPart (n/2) := by
  unfold bitPart
  have he : n=2*(n/2)+(n % 2) := by omega
  by_cases hn : n % 2=1
  · nth_rw 1 [he]
    rw [hn,Nat.bit1_bits]
    simp
  · have hN : n % 2=0 := by omega
    have hH : n/2 ≠ 0 := by omega
    nth_rw 1 [he]
    rw [hN,Nat.add_zero,Nat.bit0_bits _ hH]
    simp [hn]

lemma digit_loop (s : Four r) (m : Store r) (n : ℕ)
    (ha : m s.a=unary n) (hh : m s.h=[]) (hb : m s.b=[]) :
    Bounded s.digits m (s.outUpdate m 0 ((bitPart n).reverse++m s.o)) (20*n+1) := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases h : n=0
    · subst n
      have e : s.outUpdate m 0 ((bitPart 0).reverse++m s.o)=m := by
        simp only [bitPart,Nat.zero_bits,List.flatMap_nil,List.reverse_nil,List.nil_append]
        funext i
        by_cases hi : i=s.a <;> by_cases ho : i=s.o <;>
          simp_all [outUpdate,Function.update_of_ne] 
      rw [e]
      exact Bounded.stop (by simp [Test.run,ha,unary])
    · let a := decide (n % 2=1)
      let Q := s.outUpdate m (n/2) (a::true::m s.o)
      have ha' : Q s.a=unary (n/2) := by simp [Q,outUpdate,Function.update_of_ne s.ao]
      have hh' : Q s.h=[] := by simp [Q,outUpdate,Function.update_of_ne s.ah.symm,Function.update_of_ne s.ho,hh]
      have hb' : Q s.b=[] := by simp [Q,outUpdate,Function.update_of_ne s.ab.symm,Function.update_of_ne s.bo,hb]
      have h₁ : Bounded s.digit m Q (5*n+6) := s.digit_run m n ha hh hb
      have h₂ := ih (n/2) (by omega) Q ha' hh' hb'
      have he : s.outUpdate Q 0 ((bitPart (n/2)).reverse++Q s.o)=s.outUpdate m 0 ((bitPart n).reverse++m s.o) := by
        have eq : Q s.o=a::true::m s.o := Function.update_self _ _ _
        rw [eq,bitPart_next (by omega : 0 < n),List.reverse_append]
        have e : ([true,decide (n % 2=1)] : List Bool).reverse=[a,true] := rfl
        rw [e,List.append_assoc]
        unfold outUpdate
        funext i
        by_cases hi : i=s.a <;> by_cases ho : i=s.o <;>
          simp_all [Q,outUpdate,Function.update_of_ne]
      rw [he] at h₂
      have hT : (Test.present s.a).run m=true := by rw [unary_seen _ _ ha]; simp [show 0 < n by omega]
      have h := Bounded.loop hT h₁ h₂
      exact h.weaken (by omega)

def emitNat (s : Four r) : Command r := .seq s.digits (.edit (.put s.o false))

lemma natural_output (s : Four r) (m : Store r) (n : ℕ)
    (ha : m s.a=unary n) (hh : m s.h=[]) (hb : m s.b=[]) :
    Bounded s.emitNat m (s.outUpdate m 0 ((PEqualNP.CircuitLowerBounds.encodeNat n).reverse++m s.o))
      (20*n+2) := by
  let q := s.outUpdate m 0 ((bitPart n).reverse++m s.o)
  have h := s.digit_loop m n ha hh hb
  have e : q s.o=(bitPart n).reverse++m s.o := Function.update_self _ _ _
  have hh := Bounded.one q (.put s.o false)
  have E : (Edit.put s.o false).run q=s.outUpdate m 0
      ((PEqualNP.CircuitLowerBounds.encodeNat n).reverse++m s.o) := by
    rw [Edit.run,e,PEqualNP.CircuitLowerBounds.encodeNat,List.reverse_append]
    simp only [q,outUpdate,bitPart,List.reverse_singleton,List.cons_append,List.nil_append,update_over]
  rw [E] at hh
  exact (Bounded.seq h hh).weaken (by omega)

end Four

lemma perform_loop {r : ℕ} (j : Fin r) (body : Command r) (N K : ℕ) (M : ℕ  →  Store r)
    (hcounter : ∀ i ≤ N, ((M i) j).length=N-i)
    (hbody : ∀ i < N, Bounded body (M i) (M (i+1)) K) :
    Bounded (.loop (.present j) body) (M 0) (M N) ((K+1)*N+1) := by
  have go (n : ℕ) : ∀ i, i+n=N  → 
      Bounded (.loop (.present j) body) (M i) (M N) ((K+1)*n+1) := by
    induction n with
    | zero =>
      intro i hi
      have e : i=N := by omega
      subst i
      have h := hcounter N le_rfl
      have hc : M N j=[] := List.length_eq_zero_iff.mp (h.trans (Nat.sub_self N))
      exact Bounded.stop (by simp [Test.run,hc])
    | succ n ih =>
      intro i hi
      have hI : i < N := by omega
      have hL : (M i j).length>0 := by rw [hcounter i hI.le]; omega
      have hT : (Test.present j).run (M i)=true := by
        cases e : M i j <;> simp_all [Test.run]
      have h := Bounded.loop hT (hbody i hI) (ih (i+1) (by omega))
      exact h.weaken (by rw [Nat.mul_succ]; omega)
  exact go N 0 (by omega)

def fillTrue {r : ℕ} (i : Fin r) (n : ℕ) : Command r :=
  block (List.replicate n (.edit (.put i true)))

lemma fill_run {r : ℕ} (i : Fin r) (n : ℕ) (m : Store r) :
    Bounded (fillTrue i n) m (Function.update m i (unary n++m i)) (n+1) := by
  induction n generalizing m with
  | zero =>
    have h : Function.update m i (unary 0++m i)=m := by
      funext j
      by_cases h : j=i <;> simp [unary,h,Function.update_of_ne]
    rw [h]
    exact Bounded.one _ _
  | succ n ih =>
    let q := Function.update m i (true::m i)
    have step : Bounded (.edit (.put i true)) m q 1 := Bounded.one _ _
    have h₂ := ih q
    have hQ : q i=true::m i := Function.update_self _ _ _
    have he : Function.update q i (unary n++q i)=Function.update m i (unary (n+1)++m i) := by
      rw [hQ,show unary (n+1)=unary n++[true] by rw [unary_add]; rfl,List.append_assoc,List.singleton_append]
      exact update_over _ _ _ _
    rw [he] at h₂
    exact (step.seq h₂).weaken (by omega)

def copyCount {r : ℕ} (i j : Fin r) : Command r :=
  .loop (.present i) (.seq (.choose (.high i) (.edit (.put j true)) (.edit .nop)) (.edit (.cut i)))

lemma count_run {r : ℕ} (i j : Fin r) (hij : i ≠ j) (m : Store r) :
    Bounded (copyCount i j) m (Function.update (emptyAt m i) j (unary ((m i).count true)++m j))
      (4*(m i).length+1) := by
  have go (a : List Bool) (m : Store r) (ha : m i=a) :
      Bounded (copyCount i j) m (Function.update (emptyAt m i) j (unary (a.count true)++m j)) (4*a.length+1) := by
    induction a generalizing m with
    | nil =>
      have e : emptyAt m i=m := by
        funext k
        by_cases h : k=i <;> simp [emptyAt,ha,h,Function.update_of_ne]
      have hU : Function.update m j (m j)=m := by
        funext k
        by_cases h : k=j <;> simp [h,Function.update_of_ne]
      rw [e,show unary ([].count true)=[] by rfl,List.nil_append,hU]
      exact Bounded.stop (by simp [Test.run,ha])
    | cons a A ih =>
      let q := if a then Function.update m j (true::m j) else m
      have hq : Bounded (.choose (.high i) (.edit (.put j true)) (.edit .nop)) m q 2 := by
        cases a
        · exact Bounded.no (by simp [Test.run,ha]) (Bounded.one m .nop)
        · exact Bounded.yes (by simp [Test.run,ha]) (Bounded.one m (.put j true))
      have qi : q i=a::A := by cases a <;> simp [q,Function.update_of_ne hij,ha]
      let z := Function.update q i A
      have hCut : Bounded (.edit (.cut i)) q z 1 := by simpa [Edit.run,qi,z] using Bounded.one q (.cut i)
      have hR := ih z (Function.update_self _ _ _)
      have eq : Function.update (emptyAt z i) j (unary (A.count true)++z j)=
          Function.update (emptyAt m i) j (unary ((a::A).count true)++m j) := by
        have zg : z j=q j := by simp [z,Function.update_of_ne hij.symm]
        rw [zg]
        unfold emptyAt z
        rw [update_over]
        cases a
        · rfl
        · simp only [q,if_true,Function.update_self,List.count_cons,BEq.rfl,ite_true]
          rw [unary_add,List.append_assoc]
          rw [update_cross _ _ _ _ _ hij.symm,update_over]
          rfl
      rw [eq] at hR
      have hT : (Test.present i).run m=true := by simp [Test.run,ha]
      exact (Bounded.loop hT (hq.seq hCut) hR).weaken (by simp only [List.length_cons,Nat.mul_add]; omega)
  exact go _ _ rfl

def markLength {r : ℕ} (a b : Fin r) : Command r :=
  .loop (.present a) (.seq (.edit (.cut a)) (.edit (.put b true)))

lemma mark_len_run {r : ℕ} (a b : Fin r) (hab : a ≠ b) (m : Store r) :
    Bounded (markLength a b) m (Function.update (emptyAt m a) b (unary (m a).length++m b))
      (3*(m a).length+1) := by
  have work (L : List Bool) (m : Store r) (e : m a=L) :
      Bounded (markLength a b) m (Function.update (emptyAt m a) b (unary L.length++m b))
        (3*L.length+1) := by
    induction L generalizing m with
    | nil =>
      have ha : emptyAt m a=m := by
        funext k
        by_cases h : k=a <;> simp [emptyAt,h,e,Function.update_of_ne]
      have hB : Function.update m b (m b)=m := by
        funext k
        by_cases h : k=b <;> simp [h,Function.update_of_ne]
      simp only [List.length_nil,show unary 0=[] by rfl,List.nil_append,ha,hB,Nat.mul_zero,zero_add]
      exact Bounded.stop (by simp [Test.run,e])
    | cons bit L ih =>
      let x := Function.update m a L
      let y := Function.update x b (true::m b)
      have hx : Bounded (.edit (.cut a)) m x 1 := by
        simpa [Edit.run,e,x] using Bounded.one m (.cut a)
      have hy : Bounded (.edit (.put b true)) x y 1 := by
        simpa [Edit.run,x,y,Function.update_of_ne hab.symm] using Bounded.one x (.put b true)
      have ha : y a=L := by simp [x,y,Function.update_of_ne hab]
      have hTail := ih y ha
      have eY : Function.update (emptyAt y a) b (unary L.length++y b)=
          Function.update (emptyAt m a) b (unary (bit::L).length++m b) := by
        simp only [y,Function.update_self,List.length_cons]
        unfold emptyAt x
        rw [update_cross _ _ _ _ _ hab.symm,update_over,update_over,
          unary_add,show unary 1=[true] by rfl,List.append_assoc,List.singleton_append]
      rw [eY] at hTail
      have ht : (Test.present a).run m=true := by simp [Test.run,e]
      exact (Bounded.loop ht (hx.seq hy) hTail).weaken (by simp only [List.length_cons,Nat.mul_add]; omega)
  exact work _ m rfl

def pairsToReverse {r : ℕ} (src dst : Fin r) : Command r :=
  .seq (.loop (.high src) (.seq (.edit (.cut src)) (.edit (.moveOne src dst))))
    (.edit (.cut src))

def escapePairs (bits : List Bool) : List Bool := bits.flatMap (fun b => [true,b]) ++ [false]

lemma read_marked_bits {r : ℕ} (a b : Fin r) (hab : a ≠ b) (m : Store r) (B rest : List Bool)
    (ha : m a=escapePairs B++rest) :
    Bounded (pairsToReverse a b) m (Function.update (Function.update m a rest) b (B.reverse++m b))
      (3*B.length+2) := by
  let body := Command.seq (.edit (.cut a)) (.edit (.moveOne a b))
  have inner (B : List Bool) (m : Store r) (ha : m a=escapePairs B++rest) :
      Bounded (.loop (.high a) body) m
        (Function.update (Function.update m a (false::rest)) b (B.reverse++m b)) (3*B.length+1) := by
    induction B generalizing m with
    | nil =>
      have hA : m a=false::rest := ha
      have e : Function.update (Function.update m a (false::rest)) b (([] : List Bool).reverse++m b)=m := by
        funext k
        by_cases h : k=a <;> by_cases hj : k=b <;> simp_all [Function.update_of_ne]
      rw [e]
      exact Bounded.stop (by simp [Test.run,hA])
    | cons bit B ih =>
      let m₁ := Function.update m a (bit::(escapePairs B++rest))
      let m₂ := Function.update (Function.update m₁ a (escapePairs B++rest)) b (bit::m b)
      have hA : m a=true::bit::(escapePairs B++rest) := ha
      have hM₁ : Bounded (.edit (.cut a)) m m₁ 1 := by
        simpa [m₁,Edit.run,hA] using Bounded.one m (.cut a)
      have e₁ : m₁ a=bit::(escapePairs B++rest) := Function.update_self _ _ _
      have hM₂ : Bounded (.edit (.moveOne a b)) m₁ m₂ 1 := by
        simpa [m₂,m₁,Edit.run,e₁,Function.update_of_ne hab.symm] using Bounded.one m₁ (.moveOne a b)
      have hRest : m₂ a=escapePairs B++rest := by simp [m₂,Function.update_of_ne hab]
      have hTail := ih m₂ hRest
      have eq : Function.update (Function.update m₂ a (false::rest)) b (B.reverse++m₂ b)=
          Function.update (Function.update m a (false::rest)) b ((bit::B).reverse++m b) := by
        rw [show m₂ b=bit::m b from Function.update_self _ _ _,List.reverse_cons,List.append_assoc,
          List.singleton_append]
        dsimp only [m₂,m₁]
        rw [update_cross _ _ _ _ _ hab.symm,update_over,update_over,update_over]
      rw [eq] at hTail
      have hT : (Test.high a).run m=true := by simp [Test.run,hA]
      exact (Bounded.loop hT (hM₁.seq hM₂) hTail).weaken (by simp only [List.length_cons,Nat.mul_add]; omega)
  let p := Function.update (Function.update m a (false::rest)) b (B.reverse++m b)
  have hE : p a=false::rest := by simp [p,Function.update_of_ne hab]
  have h := Bounded.one p (.cut a)
  have h' : (Edit.cut a).run p=Function.update (Function.update m a rest) b (B.reverse++m b) := by
    simp only [Edit.run,hE,List.tail_cons,p]
    rw [update_cross _ _ _ _ _ hab.symm,update_over]
  rw [h'] at h
  exact (Bounded.seq (inner B m ha) h).weaken (by omega)


namespace Reduction

abbrev Reg := Fin 32
abbrev Script := Command 32

def input : Reg := 0
def result : Reg := 1
def reverseOut : Reg := 2
def inputClone : Reg := 3
def numberBits : Reg := 4
def vertices : Reg := 5
def lengthCap : Reg := 6
def capClone : Reg := 7
def double : Reg := 8
def temp : Reg := 9
def bitScan : Reg := 10
def uLeft : Reg := 11
def vLeft : Reg := 12
def uVal : Reg := 13
def vVal : Reg := 14
def numEdges : Reg := 15
def wideEdges : Reg := 16
def edgeBase : Reg := 17
def frameBase : Reg := 18
def target : Reg := 19
def todoVertices : Reg := 20
def eqA : Reg := 21
def eqB : Reg := 22
def bad : Reg := 23
def codeNat : Reg := 24
def half : Reg := 25
def odd : Reg := 26
def tailCount : Reg := 27

def nop : Script := .edit .nop
def inc (s : Reg) : Script := .edit (.put s true)
def pop (s : Reg) : Script := .edit (.cut s)
def clone (s t : Reg) : Script := copyAll s t temp

def shut (xs : List Reg) : Script := block (xs.map cutAll)

def binaryOutput : Four 32 :=
  ⟨codeNat,half,odd,reverseOut,by decide,by decide,by decide,by decide,by decide,by decide⟩

def writeVertex (a : Reg) (off : ℕ) : Script :=
  block [clone a codeNat,fillTrue codeNat off,inc reverseOut,binaryOutput.emitNat]

def writeMany (a : Reg) (offs : List ℕ) : Script :=
  block (offs.map (writeVertex a))

-- Saturate the header value so that an oversized header cannot cause long loops.
def decodeBit : Script :=
  block [clone vertices double,clone vertices double,
    .choose (.high numberBits) (inc double) nop,pop numberBits,cutAll vertices,
    clone lengthCap capClone,
    .loop (.present double) (block [pop double,.choose (.present capClone) (block [pop capClone,inc vertices]) nop]),
    cutAll capClone]

def readNumber : Script :=
  block [clone input inputClone,markLength inputClone lengthCap,inc lengthCap,
    pairsToReverse input numberBits,.loop (.present numberBits) decodeBit]

def clampMove (s c d : Reg) : Script :=
  .loop (.present s) (block [pop s,.choose (.present c) (block [pop c,inc d]) nop])

lemma block_nil_run {r : ℕ} (m : Store r) : Bounded (block []) m m 1 := Bounded.one m .nop

lemma pushRun (i : Reg) (b : Bool) (m : Store 32) :
    Bounded (.edit (.put i b)) m (Function.update m i (b::m i)) 1 := Bounded.one m _

lemma popRun (i : Reg) (m : Store 32) :
    Bounded (pop i) m (Function.update m i (m i).tail) 1 := Bounded.one m _

lemma replaced {α β : Type} [DecidableEq α] (m : α  →  β) (i : α) : Function.update m i (m i)=m := by
  funext k
  by_cases h : k=i <;> simp [h,Function.update_of_ne]

lemma cut_n {i : Reg} {m : Store 32} {n : ℕ} (h : m i=unary (n+1)) :
    Bounded (pop i) m (Function.update m i (unary n)) 1 := by
  simpa only [h,unary_succ,List.tail_cons] using popRun i m

lemma inc_n {i : Reg} {m : Store 32} {n : ℕ} (h : m i=unary n) :
    Bounded (inc i) m (Function.update m i (unary (n+1))) 1 := by
  simpa only [h,unary_succ,inc] using pushRun i true m

lemma present_cons (i : Reg) (m : Store 32) (b : Bool) (x : List Bool) (h : m i=b::x) :
    (Test.present i).run m=true := by simp [Test.run,h]

def chunk (xs : List ℕ) : List Bool :=
  xs.flatMap (fun n => true::PEqualNP.CircuitLowerBounds.encodeNat n)

def appendOut (m : Store 32) (xs : List ℕ) : Store 32 :=
  Function.update m reverseOut ((chunk xs).reverse++m reverseOut)

lemma append_out_cat (m : Store 32) (xs ys : List ℕ) :
    appendOut (appendOut m xs) ys=appendOut m (xs++ys) := by
  simp [appendOut,chunk,List.reverse_append,update_over,List.append_assoc]

lemma append_out_nil (m : Store 32) : appendOut m []=m := by simp [appendOut,chunk,replaced]

lemma append_out_other (m : Store 32) (xs : List ℕ) {i : Reg} (h : i ≠ reverseOut) :
    appendOut m xs i=m i := Function.update_of_ne h _ _

set_option maxRecDepth 3000 in
lemma write_vertex_run (a : Reg) (ac : a ≠ codeNat) (at' : a ≠ temp) (m : Store 32)
    (n off : ℕ) (ha : m a=unary n) (hN : m codeNat=[]) (hH : m half=[])
    (hO : m odd=[]) (hT : m temp=[]) :
    Bounded (writeVertex a off) m (appendOut m [n+off]) (25*n+21*off+7) := by
  let A := Function.update m codeNat (unary n)
  let B := Function.update m codeNat (unary (n+off))
  let C := Function.update B reverseOut (true::m reverseOut)
  have hA : Bounded (clone a codeNat) m A (5*n+2) := by
    simpa [A,clone,ha,hN,unary_len] using copy_spec a codeNat temp ac at' (by decide) m hT
  have hB : Bounded (fillTrue codeNat off) A B (off+1) := by
    have e : off+n=n+off := Nat.add_comm _ _
    simpa [A,B,← unary_add,e,update_over] using fill_run codeNat off A
  have bs : B reverseOut=m reverseOut := by simp [B,reverseOut,codeNat]
  have hC : Bounded (inc reverseOut) B C 1 := by simpa [C,inc,bs] using pushRun reverseOut true B
  have cn : C binaryOutput.a=unary (n+off) := by simp [C,B,binaryOutput,codeNat,reverseOut]
  have ch : C binaryOutput.h=[] := by simpa [C,B,binaryOutput,codeNat,reverseOut,half] using hH
  have cb : C binaryOutput.b=[] := by simpa [C,B,binaryOutput,codeNat,reverseOut,odd] using hO
  have hD := binaryOutput.natural_output C (n+off) cn ch cb
  have e : binaryOutput.outUpdate C 0 ((PEqualNP.CircuitLowerBounds.encodeNat (n+off)).reverse++C binaryOutput.o)
      =appendOut m [n+off] := by
    have ho : C binaryOutput.o=true::m reverseOut := Function.update_self _ _ _
    rw [ho]
    change Function.update (Function.update (Function.update (Function.update m codeNat (unary (n+off))) reverseOut
      (true::m reverseOut)) codeNat []) reverseOut _=_
    rw [update_cross _ reverseOut codeNat _ _ (by decide),update_over,update_over]
    have he : Function.update m codeNat []=m := hN ▸ replaced m codeNat
    simp [appendOut,chunk,List.reverse_cons,List.append_assoc,he]
  rw [e] at hD
  exact (hA.seq (hB.seq (hC.seq (hD.seq (block_nil_run _))))).weaken (by omega)

lemma write_many_run (a : Reg) (ac : a ≠ codeNat) (at' : a ≠ temp) (ao : a ≠ reverseOut)
    (m : Store 32) (n k : ℕ) (xs : List ℕ) (ha : m a=unary n) (hN : m codeNat=[])
    (hH : m half=[]) (hO : m odd=[]) (hT : m temp=[]) (hk : ∀ i∈xs,i ≤ k) :
    Bounded (writeMany a xs) m (appendOut m (xs.map (n+·))) ((25*n+21*k+7)*xs.length+1) := by
  induction xs generalizing m with
  | nil => simpa [writeMany,append_out_nil] using block_nil_run m
  | cons x xs ih =>
    let Q := appendOut m [n+x]
    have Qh {i : Reg} (h : i ≠ reverseOut) : Q i=m i := append_out_other m _ h
    have hA := write_vertex_run a ac at' m n x ha hN hH hO hT
    have hB := ih Q ((Qh ao).trans ha) ((Qh (by decide)).trans hN) ((Qh (by decide)).trans hH)
      ((Qh (by decide)).trans hO) ((Qh (by decide)).trans hT) (fun i hi => hk i (List.mem_cons_of_mem _ hi))
    change Bounded _ Q (appendOut Q (xs.map (n+·))) _ at hB
    unfold Q at hB
    rw [append_out_cat] at hB
    exact (hA.seq hB).weaken (by have h := hk x (by simp); simp only [List.length_cons,Nat.mul_succ]; omega)

lemma clamp_move_run (s c d : Reg) (sc : s ≠ c) (sd : s ≠ d) (cd : c ≠ d)
    (m : Store 32) (n k a : ℕ) (hs : m s=unary n) (hc : m c=unary k)
    (hd : m d=unary a) :
    Bounded (clampMove s c d) m (store3 m s c d [] (unary (k-n)) (unary (a+min k n))) (7*n+1) := by
  induction n generalizing m k a with
  | zero =>
    have e : store3 m s c d [] (unary (k-0)) (unary (a+min k 0))=m := by
      have H : m s=[] := hs
      simp only [Nat.sub_zero,Nat.min_zero,Nat.add_zero,← H,← hc,← hd,store3,replaced]
    rw [e]
    exact Bounded.stop (by simp [Test.run,hs,unary])
  | succ n ih =>
    have hT := present_cons s m true _ hs
    let P := Function.update m s (unary n)
    have hP : Bounded (pop s) m P 1 := cut_n hs
    have ps : P s=unary n := Function.update_self _ _ _
    have pc : P c=unary k := by simp [P,Function.update_of_ne sc.symm,hc]
    have pd : P d=unary a := by simp [P,Function.update_of_ne sd.symm,hd]
    cases k with
    | zero =>
      have ht : (Test.present c).run P=false := by simp [Test.run,pc,unary]
      have hq : Bounded (.choose (.present c) (block [pop c,inc d]) nop) P P 2 :=
        Bounded.no ht (Bounded.one P .nop)
      have hS := Bounded.seq hP (hq.seq (block_nil_run P))
      have hI := ih P 0 a ps pc pd
      have e : store3 P s c d [] (unary (0-n)) (unary (a+min 0 n)) =
          store3 m s c d [] (unary (0-(n+1))) (unary (a+min 0 (n+1))) := by
        simp [P,store3,update_over]
      rw [e] at hI
      exact (Bounded.loop hT hS hI).weaken (by omega)
    | succ k =>
      let Q := Function.update P c (unary k)
      let R := Function.update Q d (unary (a+1))
      have qt : Q d=unary a := by simp [Q,Function.update_of_ne cd.symm,pd]
      have hQ : Bounded (pop c) P Q 1 := cut_n pc
      have hR : Bounded (inc d) Q R 1 := inc_n qt
      have hC := Bounded.yes (q := nop) (present_cons c P true _ pc)
        (hQ.seq (hR.seq (block_nil_run R)))
      have hS := hP.seq (hC.seq (block_nil_run R))
      have rs : R s=unary n := by simp [R,Q,ps,Function.update_of_ne sc,Function.update_of_ne sd]
      have rc : R c=unary k := by simp [R,Q,Function.update_of_ne cd]
      have rd : R d=unary (a+1) := Function.update_self _ _ _
      have hI := ih R k (a+1) rs rc rd
      have e : store3 R s c d [] (unary (k-n)) (unary (a+1+min k n)) =
          store3 m s c d [] (unary (k+1-(n+1))) (unary (a+min (k+1) (n+1))) := by
        rw [show k+1-(n+1)=k-n by omega,show min (k+1) (n+1)=min k n+1 by omega,
          show a+1+min k n=a+(min k n+1) by omega]
        apply store3_congr
        intro i is ic id
        simp [R,Q,P,Function.update_of_ne is,Function.update_of_ne ic,Function.update_of_ne id]
      rw [e] at hI
      exact (Bounded.loop hT hS hI).weaken (by omega)

lemma head_add_run (s d : Reg) (m : Store 32) (b : Bool) (bs : List Bool) (n : ℕ)
    (hs : m s=b::bs) (hd : m d=unary n) :
    Bounded (.choose (.high s) (inc d) nop) m
      (Function.update m d (unary (n+b.toNat))) 2 := by
  cases b
  · have e : Function.update m d (unary (n+false.toNat))=m := by
      rw [show n+false.toNat=n by rfl,← hd,replaced]
    rw [e]
    exact Bounded.no (by simp [Test.run,hs]) (Bounded.one m .nop)
  · exact Bounded.yes (by simp [Test.run,hs]) (inc_n hd)

def dState (m : Store 32) (bs : List Bool) (n : ℕ) : Store 32 :=
  Function.update (Function.update m numberBits bs) vertices (unary n)

lemma d_bit_run (m : Store 32) (b : Bool) (bs : List Bool) (n k : ℕ)
    (hb : m numberBits=b::bs) (hn : m vertices=unary n) (hk : m lengthCap=unary k)
    (hd : m double=[]) (hc : m capClone=[]) (ht : m temp=[]) (hlim : n ≤ k) :
    Bounded decodeBit m (dState m bs (min k (2*n+b.toNat))) (40*(k+1)) := by
  let A := Function.update m double (unary n)
  let B := Function.update A double (unary (n+n))
  let C := Function.update B double (unary (n+n+b.toNat))
  let D := Function.update C numberBits bs
  let E := emptyAt D vertices
  let F := Function.update E capClone (unary k)
  let G := store3 F double capClone vertices [] (unary (k-(n+n+b.toNat))) (unary (min k (n+n+b.toNat)))
  have hA : Bounded (clone vertices double) m A (5*n+2) := by
    simpa [A,hn,hd,unary_len,clone] using copy_spec vertices double temp (by decide) (by decide) (by decide) m ht
  have aV : A vertices=unary n := by rw [show A vertices=m vertices from Function.update_of_ne (by decide) _ _,hn]
  have aD : A double=unary n := Function.update_self _ _ _
  have aT : A temp=[] := by rw [show A temp=m temp from Function.update_of_ne (by decide) _ _,ht]
  have hB : Bounded (clone vertices double) A B (5*n+2) := by
    simpa [B,aV,aD,unary_len,← unary_add,clone] using
      copy_spec vertices double temp (by decide) (by decide) (by decide) A aT
  have bB : B numberBits=b::bs := by
    simpa [B,A,Function.update_of_ne (show numberBits ≠ double by decide)] using hb
  have bD : B double=unary (n+n) := Function.update_self _ _ _
  have hC : Bounded (.choose (.high numberBits) (inc double) nop) B C 2 :=
    head_add_run _ _ _ _ _ _ bB bD
  have cB : C numberBits=b::bs := by
    simpa [C,Function.update_of_ne (show numberBits ≠ double by decide)] using bB
  have hD : Bounded (pop numberBits) C D 1 := by simpa [D,cB] using popRun numberBits C
  have dV : D vertices=unary n := by
    simpa [D,C,B,A,Function.update_of_ne (show vertices ≠ double by decide),
      Function.update_of_ne (show vertices ≠ numberBits by decide)] using hn
  have hE : Bounded (cutAll vertices) D E (2*n+1) := by
    simpa [E,dV,unary_len] using clear_spec vertices D
  have eK : E lengthCap=unary k := by
    simpa [E,D,C,B,A,emptyAt,numberBits,vertices,lengthCap,double] using hk
  have eC : E capClone=[] := by
    simpa [E,D,C,B,A,emptyAt,numberBits,vertices,capClone,double] using hc
  have eT : E temp=[] := by
    simpa [E,D,C,B,A,emptyAt,numberBits,vertices,temp,double] using ht
  have hF : Bounded (clone lengthCap capClone) E F (5*k+2) := by
    simpa [F,eK,eC,unary_len,clone] using
      copy_spec lengthCap capClone temp (by decide) (by decide) (by decide) E eT
  have fD : F double=unary (n+n+b.toNat) := by simp [F,E,D,C,emptyAt,capClone,vertices,numberBits,double]
  have fC : F capClone=unary k := Function.update_self _ _ _
  have fV : F vertices=unary 0 := by simp [F,E,emptyAt,vertices,capClone,unary]
  have hG : Bounded (clampMove double capClone vertices) F G (7*(n+n+b.toNat)+1) := by
    simpa [G] using clamp_move_run double capClone vertices (by decide) (by decide) (by decide)
      F _ _ 0 fD fC fV
  have gC : G capClone=unary (k-(n+n+b.toNat)) := by simp [G,store3,capClone,vertices]
  have hH := clear_spec capClone G
  have he : emptyAt G capClone=dState m bs (min k (2*n+b.toNat)) := by
    rw [show 2*n=n+n by omega]
    funext i
    by_cases ib : i=numberBits
    · subst i
      simp [G,F,E,D,store3,dState,emptyAt,numberBits,vertices,capClone,double]
    · by_cases iv : i=vertices
      · subst i
        simp [G,store3,dState,emptyAt,vertices,capClone]
      · by_cases ic : i=capClone
        · subst i
          simp [dState,emptyAt,hc,Function.update_of_ne (show capClone ≠ numberBits by decide),
            Function.update_of_ne (show capClone ≠ vertices by decide)]
        · by_cases id : i=double
          · subst i
            simp [G,store3,dState,emptyAt,hd,Function.update_of_ne (show double ≠ capClone by decide),
              Function.update_of_ne (show double ≠ numberBits by decide),
              Function.update_of_ne (show double ≠ vertices by decide)]
          · simp [G,F,E,D,C,B,A,store3,dState,emptyAt,Function.update_of_ne ib,Function.update_of_ne iv,
              Function.update_of_ne ic,Function.update_of_ne id]
  rw [he,gC,unary_len] at hH
  have HR := hA.seq (hB.seq (hC.seq (hD.seq (hE.seq (hF.seq (hG.seq
    (hH.seq (block_nil_run _))))))))
  have hbit : b.toNat ≤ 1 := by cases b <;> decide
  exact HR.weaken (by omega)

def dValue (k n : ℕ) (bs : List Bool) : ℕ :=
  bs.foldl (fun v b => min k (2*v+b.toNat)) n

lemma d_loop_run (m : Store 32) (bs : List Bool) (n k : ℕ)
    (hb : m numberBits=bs) (hn : m vertices=unary n) (hk : m lengthCap=unary k)
    (hd : m double=[]) (hc : m capClone=[]) (ht : m temp=[]) (hlim : n ≤ k) :
    Bounded (.loop (.present numberBits) decodeBit) m
      (dState m [] (dValue k n bs)) ((40*(k+1)+1)*bs.length+1) := by
  induction bs generalizing m n with
  | nil =>
    have e : dState m [] (dValue k n [])=m := by
      simp only [dValue,List.foldl_nil,dState]
      rw [← hb,replaced,← hn,replaced]
    rw [e]
    exact Bounded.stop (by simp [Test.run,hb])
  | cons b bs ih =>
    let v := min k (2*n+b.toNat)
    let Q := dState m bs v
    have hA : Bounded decodeBit m Q (40*(k+1)) := d_bit_run m b bs n k hb hn hk hd hc ht hlim
    have qB : Q numberBits=bs := by simp [Q,dState,numberBits,vertices]
    have qV : Q vertices=unary v := Function.update_self _ _ _
    have qK : Q lengthCap=unary k := by simpa [Q,dState,vertices,numberBits,lengthCap] using hk
    have qD : Q double=[] := by simpa [Q,dState,vertices,numberBits,double] using hd
    have qC : Q capClone=[] := by simpa [Q,dState,vertices,numberBits,capClone] using hc
    have qT : Q temp=[] := by simpa [Q,dState,vertices,numberBits,temp] using ht
    have hB := ih Q v qB qV qK qD qC qT (min_le_left _ _)
    have he : dState Q [] (dValue k v bs)=dState m [] (dValue k n (b::bs)) := by
      unfold Q dState
      rw [update_cross _ vertices numberBits _ _ (by decide),update_over,update_over]
      rfl
    rw [he] at hB
    exact (Bounded.loop (present_cons _ _ b bs hb) hA hB).weaken (by simp only [List.length_cons,Nat.mul_succ]; omega)

def rawValue (n : ℕ) (bs : List Bool) : ℕ :=
  bs.foldl (fun v b => 2*v+b.toNat) n

lemma clamp_value (k n : ℕ) (bs : List Bool) :
    dValue k (min k n) bs=min k (rawValue n bs) := by
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    change dValue k (min k (2*min k n+b.toNat)) bs=min k (rawValue (2*n+b.toNat) bs)
    rw [show min k (2*min k n+b.toNat)=min k (2*n+b.toNat) by omega,ih]

lemma bits_value (n : ℕ) : rawValue 0 n.bits.reverse=n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n=0
    · subst n; simp [rawValue]
    · let b := decide (n % 2=1)
      have hbits : n.bits=b::(n/2).bits := by
        have e : n=2*(n/2)+(n % 2) := by omega
        by_cases hn : n % 2=1
        · nth_rw 1 [e]; rw [hn,Nat.bit1_bits]; simp [b,hn]
        · have ez : n % 2=0 := by omega
          nth_rw 1 [e]; rw [ez,Nat.add_zero,Nat.bit0_bits _ (by omega)]; simp [b,hn]
      rw [hbits,List.reverse_cons]
      simp only [rawValue,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [← rawValue,ih (n/2) (by omega)]
      by_cases he : n % 2=1
      · simp [b,he] <;> omega
      · simp [b,he] <;> omega

def inputWord (n : ℕ) (bits : List Bool) : List Bool :=
  PEqualNP.CircuitLowerBounds.encodeNat n++bits

def cap (n : ℕ) (bits : List Bool) : ℕ := (inputWord n bits).length+1

def readStore (n : ℕ) (bits : List Bool) : Store 32 :=
  Function.update (Function.update (loadStore input bits) lengthCap (unary (cap n bits)))
    vertices (unary (min (cap n bits) n))

set_option maxRecDepth 3000 in
lemma read_number_run (n : ℕ) (bits : List Bool) :
    Bounded readNumber (loadStore input (inputWord n bits)) (readStore n bits)
      (60*(cap n bits+1)^2) := by
  let W := inputWord n bits
  let A := loadStore input W
  let B := Function.update A inputClone W
  let C := Function.update A lengthCap (unary W.length)
  let D := Function.update A lengthCap (unary (cap n bits))
  let E := Function.update (Function.update D input bits) numberBits n.bits.reverse
  have hA : Bounded (clone input inputClone) A B (5*W.length+2) := by
    simpa [A,B,loadStore,input,inputClone,clone] using
      copy_spec input inputClone temp (by decide) (by decide) (by decide) A (by simp [A,loadStore,temp,input])
  have hB : Bounded (markLength inputClone lengthCap) B C (3*W.length+1) := by
    have h := mark_len_run inputClone lengthCap (by decide) B
    have e : emptyAt B inputClone=A := by
      simp [B,emptyAt,update_over,replaced,show A inputClone=[] by simp [A,loadStore,inputClone,input]]
    rw [e] at h
    simpa [B,C,A,loadStore,input,inputClone,lengthCap] using h
  have hC : Bounded (inc lengthCap) C D 1 := by
    have h := inc_n (show C lengthCap=unary W.length from Function.update_self _ _ _)
    simpa [C,D,cap,W,update_over] using h
  have hD : Bounded (pairsToReverse input numberBits) D E (3*n.bits.length+2) := by
    have h : D input=escapePairs n.bits++bits := by
      simp [D,A,loadStore,lengthCap,input,W,inputWord,escapePairs,PEqualNP.CircuitLowerBounds.encodeNat]
    simpa [E,D,A,loadStore,numberBits,input,lengthCap] using
      read_marked_bits input numberBits (by decide) D n.bits bits h
  have eB : E numberBits=n.bits.reverse := Function.update_self _ _ _
  have eV : E vertices=unary 0 := by simp [E,D,A,loadStore,numberBits,input,lengthCap,vertices,unary]
  have eK : E lengthCap=unary (cap n bits) := by simp [E,D,lengthCap,numberBits,input]
  have eD : E double=[] := by simp [E,D,A,loadStore,numberBits,input,lengthCap,double]
  have eC : E capClone=[] := by simp [E,D,A,loadStore,numberBits,input,lengthCap,capClone]
  have eT : E temp=[] := by simp [E,D,A,loadStore,numberBits,input,lengthCap,temp]
  have hE := d_loop_run E n.bits.reverse 0 (cap n bits) eB eV eK eD eC eT (Nat.zero_le _)
  have ev : dValue (cap n bits) 0 n.bits.reverse=min (cap n bits) n := by
    simpa [bits_value] using clamp_value (cap n bits) 0 n.bits.reverse
  have ef : dState E [] (dValue (cap n bits) 0 n.bits.reverse)=readStore n bits := by
    rw [ev]
    have er (X Y : List Bool) : Function.update (loadStore input X) input Y=loadStore input Y := by
      funext i
      by_cases hi : i=input <;> simp [loadStore,Function.update_of_ne,hi]
    unfold dState E D A readStore
    rw [update_over,update_cross _ lengthCap input _ _ (by decide),er]
    have eb : (Function.update (loadStore input bits) lengthCap (unary (cap n bits))) numberBits=[] := by
      simp [loadStore,lengthCap,numberBits,input]
    rw [← eb,replaced]
  rw [ef,List.length_reverse] at hE
  have H := hA.seq (hB.seq (hC.seq (hD.seq (hE.seq (block_nil_run _)))))
  have hb : n.bits.length ≤ W.length := by
    unfold W inputWord PEqualNP.CircuitLowerBounds.encodeNat
    simp
    induction n.bits with
    | nil => simp
    | cons b bs ih => simp at *; omega
  have hW : W.length+1=cap n bits := rfl
  refine H.weaken ?_
  have hB' : n.bits.length ≤ cap n bits+1 := by omega
  have hP := Nat.mul_le_mul_left (40*(cap n bits+1)+1) hB'
  nlinarith

def measureEdges : Script :=
  block [clone input inputClone,copyCount inputClone numEdges,clone numEdges tailCount,
    .loop (.present tailCount) (block [pop tailCount,fillTrue wideEdges 11])]

def scaledMove (s d : Reg) (k : ℕ) : Script :=
  .loop (.present s) (block [pop s,fillTrue d k])

lemma fill_n {i : Reg} {m : Store 32} {n : ℕ} (h : m i=unary n) (k : ℕ) :
    Bounded (fillTrue i k) m (Function.update m i (unary (n+k))) (k+1) := by
  simpa only [h,← unary_add,Nat.add_comm k n] using fill_run i k m

lemma scaled_move_run (s d : Reg) (sd : s ≠ d) (m : Store 32) (n a k : ℕ)
    (hs : m s=unary n) (hd : m d=unary a) :
    Bounded (scaledMove s d k) m (Function.update (emptyAt m s) d (unary (a+k*n))) ((k+4)*n+1) := by
  induction n generalizing m a with
  | zero =>
    have hm : emptyAt m s=m := by
      have e : m s=[] := hs
      simp only [emptyAt,← e,replaced]
    simp only [hm,Nat.mul_zero,Nat.add_zero,← hd,replaced,zero_add]
    exact Bounded.stop (by simp [Test.run,hs,unary])
  | succ n ih =>
    let A := Function.update m s (unary n)
    let B := Function.update A d (unary (a+k))
    have hA : Bounded (pop s) m A 1 := cut_n hs
    have ha : A d=unary a := by simp [A,Function.update_of_ne sd.symm,hd]
    have hB : Bounded (fillTrue d k) A B (k+1) := fill_n ha k
    have bs : B s=unary n := by simp [B,A,Function.update_of_ne sd]
    have bd : B d=unary (a+k) := Function.update_self _ _ _
    have hT := ih B (a+k) bs bd
    have E : Function.update (emptyAt B s) d (unary (a+k+k*n)) =
        Function.update (emptyAt m s) d (unary (a+k*(n+1))) := by
      simp only [B,A,emptyAt]
      rw [update_cross _ d s _ _ sd.symm,update_over,update_over,Nat.mul_succ]
      congr 2
      omega
    rw [E] at hT
    exact (Bounded.loop (present_cons _ _ true _ hs) (hA.seq (hB.seq (block_nil_run _))) hT).weaken
      (by rw [Nat.mul_succ]; omega)

def edgeStore (m : Store 32) (e : ℕ) : Store 32 :=
  Function.update (Function.update m numEdges (unary e)) wideEdges (unary (11*e))

lemma measure_edges_run (m : Store 32) (bits : List Bool)
    (hi : m input=bits) (hc : m inputClone=[]) (hn : m numEdges=[]) (hw : m wideEdges=[])
    (ht : m tailCount=[]) (hT : m temp=[]) :
    Bounded measureEdges m (edgeStore m (bits.count true)) (30*(bits.length+1)) := by
  let e := bits.count true
  let A := Function.update m inputClone bits
  let B := Function.update m numEdges (unary e)
  let C := Function.update B tailCount (unary e)
  have hA : Bounded (clone input inputClone) m A (5*bits.length+2) := by
    simpa [A,hi,hc,clone] using copy_spec input inputClone temp (by decide) (by decide) (by decide) m hT
  have hB : Bounded (copyCount inputClone numEdges) A B (4*bits.length+1) := by
    have h := count_run inputClone numEdges (by decide) A
    have he : emptyAt A inputClone=m := by
      unfold emptyAt A
      rw [update_over,← hc,replaced]
    rw [he] at h
    simpa [A,B,e,hn,Function.update_of_ne (show numEdges ≠ inputClone by decide)] using h
  have hC : Bounded (clone numEdges tailCount) B C (5*e+2) := by
    have h := copy_spec numEdges tailCount temp (by decide) (by decide) (by decide) B
        (by simpa [B,numEdges,temp] using hT)
    rw [show B numEdges=unary e from Function.update_self _ _ _,
      show B tailCount=[] by simpa [B,tailCount,numEdges] using ht,unary_len,List.append_nil] at h
    exact h
  have cw : C wideEdges=unary 0 := by simpa [C,B,wideEdges,tailCount,numEdges,unary] using hw
  have hD := scaled_move_run tailCount wideEdges (by decide) C e 0 11 (Function.update_self _ _ _) cw
  have hE : Function.update (emptyAt C tailCount) wideEdges (unary (0+11*e))=edgeStore m e := by
    have h : B tailCount=[] := by simpa [B,tailCount,numEdges] using ht
    simp only [C,emptyAt,update_over,Nat.zero_add,← h,replaced,edgeStore,B]
  rw [hE] at hD
  have h := hA.seq (hB.seq (hC.seq (hD.seq (block_nil_run _))))
  have he : e ≤ bits.length := List.count_le_length
  exact h.weaken (by omega)

def cancel : Script :=
  .loop (.present eqA) (.seq (pop eqA) (.choose (.present eqB) (pop eqB) (inc bad)))

def flushEq (next : Script) : Script := block [cutAll eqB,cutAll bad,next]

def equality (a b : Reg) (yes no : Script) : Script :=
  block [clone a eqA,clone b eqB,cancel,
    .choose (.present eqB) (flushEq no) (.choose (.present bad) (flushEq no) (flushEq yes))]

def cancelState (m : Store 32) (a b z : ℕ) : Store 32 :=
  store3 m eqA eqB bad (unary a) (unary b) (unary z)

lemma cancel_state_self (m : Store 32) (a b z : ℕ) (ha : m eqA=unary a)
    (hb : m eqB=unary b) (hz : m bad=unary z) : cancelState m a b z=m := by
  simp only [cancelState,store3,← ha,← hb,← hz,replaced]

lemma cancelled (m : Store 32) (a b z : ℕ) :
    Bounded cancel (cancelState m a b z) (cancelState m 0 (b-a) (z+(a-b))) (4*a+1) := by
  have readA (x y w : ℕ) : cancelState m x y w eqA=unary x := by simp [cancelState,store3,eqA,eqB,bad]
  have readB (x y w : ℕ) : cancelState m x y w eqB=unary y := by simp [cancelState,store3,eqA,eqB,bad]
  have readZ (x y w : ℕ) : cancelState m x y w bad=unary w := by simp [cancelState,store3]
  have setA (a₁ a₂ b z : ℕ) : Function.update (cancelState m a₁ b z) eqA (unary a₂)=cancelState m a₂ b z := by
    simp only [cancelState,store3]
    rw [update_cross _ bad eqA _ _ (by decide),update_cross _ eqB eqA _ _ (by decide),update_over]
  have setB (a b₁ b₂ z : ℕ) : Function.update (cancelState m a b₁ z) eqB (unary b₂)=cancelState m a b₂ z := by
    simp only [cancelState,store3]
    rw [update_cross _ bad eqB _ _ (by decide),update_over]
  have setZ (a b z₁ z₂ : ℕ) : Function.update (cancelState m a b z₁) bad (unary z₂)=cancelState m a b z₂ := by
    simp only [cancelState,store3,update_over]
  induction a generalizing b z with
  | zero =>
    simp only [Nat.sub_zero,Nat.zero_sub,Nat.add_zero,Nat.mul_zero,zero_add]
    exact Bounded.stop (by simp [Test.run,readA,unary])
  | succ a ih =>
    have hA := cut_n (readA (a+1) b z)
    rw [setA] at hA
    have hT := present_cons _ _ true _ (readA (a+1) b z)
    cases b with
    | zero =>
      have hZ := inc_n (readZ a 0 z)
      rw [setZ] at hZ
      have hB := Bounded.no (t := .present eqB) (p := pop eqB) (by simp [Test.run,readB,unary]) hZ
      have hR := ih 0 (z+1)
      simp only [Nat.zero_sub,Nat.sub_zero] at hR ⊢
      rw [show z+1+a=z+(a+1) by omega] at hR
      have H := Bounded.loop hT (hA.seq hB) hR
      exact H.weaken (by omega)
    | succ b =>
      have hC := cut_n (readB a (b+1) z)
      rw [setB] at hC
      have hB := Bounded.yes (t := .present eqB) (q := inc bad)
        (present_cons _ _ true _ (readB a (b+1) z)) hC
      have hR := ih b z
      have H : Bounded cancel (cancelState m (a+1) (b+1) z)
          (cancelState m 0 (b-a) (z+(a-b))) (1+2+(4*a+1)+1) :=
        Bounded.loop hT (hA.seq hB) hR
      rw [show b+1-(a+1)=b-a by omega,show a+1-(b+1)=a-b by omega]
      refine H.weaken ?_
      omega

set_option maxRecDepth 3000 in
lemma equality_run (a b : Reg) (m P Q : Store 32) (u v K : ℕ) (Y N : Script)
    (aA : a ≠ eqA) (aT : a ≠ temp) (bA : b ≠ eqA) (bB : b ≠ eqB) (bT : b ≠ temp)
    (ha : m a=unary u) (hb : m b=unary v)
    (hA : m eqA=[]) (hB : m eqB=[]) (hZ : m bad=[]) (hT : m temp=[])
    (hy : Bounded Y m P K) (hn : Bounded N m Q K) :
    Bounded (equality a b Y N) m (if u=v then P else Q) (K+11*u+7*v+12) := by
  let D := Function.update m eqA (unary u)
  let E := Function.update D eqB (unary v)
  let F := cancelState m 0 (v-u) (u-v)
  have hD : Bounded (clone a eqA) m D (5*u+2) := by
    simpa [D,ha,hA,clone,unary_len] using copy_spec a eqA temp aA aT (by decide) m hT
  have hE : Bounded (clone b eqB) D E (5*v+2) := by
    simpa [D,E,Function.update_of_ne bA,Function.update_of_ne (show eqB ≠ eqA by decide),hb,hB,clone,unary_len]
      using copy_spec b eqB temp bB bT (by decide) D (by simpa [D,temp,eqA] using hT)
  have hF : Bounded cancel E F (4*u+1) := by
    have he (p q : ℕ) : cancelState m p q 0=Function.update (Function.update m eqA (unary p)) eqB (unary q) := by
      simp only [cancelState,store3,show unary 0=[] by rfl]
      rw [update_cross _ eqB bad _ _ (by decide),update_cross _ eqA bad _ _ (by decide),← hZ,replaced]
    simpa [F,E,D,he] using cancelled m u v 0
  have fB : F eqB=unary (v-u) := by simp [F,cancelState,store3,eqB,bad]
  let G := cancelState m 0 0 (u-v)
  have hG : Bounded (cutAll eqB) F G (2*(v-u)+1) := by
    have he : emptyAt F eqB=G := by
      simp only [F,G,cancelState,store3,emptyAt,show unary 0=[] by rfl]
      rw [update_cross _ bad eqB _ _ (by decide),update_over]
    simpa only [he,fB,unary_len] using clear_spec eqB F
  have hI : Bounded (cutAll bad) G m (2*(u-v)+1) := by
    have hgb : G bad=unary (u-v) := by simp [G,cancelState,store3]
    have h := clear_spec bad G
    have he : emptyAt G bad=m := by
      have hm : emptyAt G bad=cancelState m 0 0 0 := by simp [G,cancelState,store3,emptyAt,update_over,unary]
      exact hm.trans (cancel_state_self m 0 0 0 hA hB hZ)
    simpa only [he,hgb,unary_len] using h
  have advance {s : Script} {W : Store 32} (h : Bounded s m W K) :
      Bounded (flushEq s) F W (K+2*u+2*v+3) :=
    (hG.seq (hI.seq (h.seq (block_nil_run W)))).weaken (by omega)
  have ff : F bad=unary (u-v) := by simp [F,cancelState,store3]
  have hChoice : Bounded (.choose (.present eqB) (flushEq N)
      (.choose (.present bad) (flushEq N) (flushEq Y))) F (if u=v then P else Q) (K+2*u+2*v+5) := by
    by_cases h : u=v
    · simp only [if_pos h]
      exact Bounded.no (by rw [unary_seen _ _ fB]; simp [h])
        (Bounded.no (by rw [unary_seen _ _ ff]; simp [h]) (advance hy))
    · simp only [if_neg h]
      by_cases hv : u < v
      · exact (Bounded.yes (by rw [unary_seen _ _ fB]; simp [show 0 < v-u by omega]) (advance hn)).weaken (by omega)
      · exact Bounded.no (by rw [unary_seen _ _ fB]; simp [show v-u=0 by omega])
          (Bounded.yes (by rw [unary_seen _ _ ff]; simp [show 0 < u-v by omega]) (advance hn))
  exact (hD.seq (hE.seq (hF.seq (hChoice.seq (block_nil_run _))))).weaken (by omega)

def offsets (blue side : Bool) : List ℕ := (fanLocal blue side).map slotVal

def activeCell (blue : Bool) : Script :=
  block [equality uVal target (writeMany edgeBase (offsets blue false)) nop,
    equality vVal target (writeMany edgeBase (offsets blue true)) nop,
    fillTrue edgeBase 11]

def pairRun (blue : Bool) : Script :=
  block [.choose (.high bitScan) (activeCell blue) nop,pop bitScan,pop vLeft,inc vVal]

def workRegs : List Reg := [temp,codeNat,half,odd,eqA,eqB,bad]
def Clean (m : Store 32) : Prop := ∀ i∈workRegs,m i=[]

lemma clean_upd (m : Store 32) (h : Clean m) (i : Reg) (hi : i∉workRegs) (x : List Bool) :
    Clean (Function.update m i x) := by
  intro j hj
  have e : j ≠ i := fun e => hi (e ▸ hj)
  rw [Function.update_of_ne e]
  exact h j hj

lemma clean_out (m : Store 32) (h : Clean m) (x : List ℕ) : Clean (appendOut m x) :=
  clean_upd m h reverseOut (by decide) _

lemma append_out_update (m : Store 32) (i : Reg) (v : List Bool) (h : i ≠ reverseOut) (xs : List ℕ) :
    appendOut (Function.update m i v) xs=Function.update (appendOut m xs) i v := by
  unfold appendOut
  rw [Function.update_of_ne h.symm,update_cross _ i reverseOut _ _ h]

lemma clone_into (i j : Reg) (m : Store 32) (hij : i ≠ j) (hit : i ≠ temp) (hjt : j ≠ temp)
    (h : m temp=[]) (hj : m j=[]) :
    Bounded (clone i j) m (Function.update m j (m i)) (5*(m i).length+2) := by
  simpa only [clone,hj,List.append_nil] using copy_spec i j temp hij hit hjt m h

lemma clear_set (m : Store 32) (i j : Reg) (v : List Bool) (h : m i=[]) (ij : i ≠ j) :
    emptyAt (Function.update m j v) i=Function.update m j v := by
  have H : (Function.update m j v) i=[] := (Function.update_of_ne ij _ _).trans h
  rw [emptyAt,← H,replaced]

lemma restore_at (m : Store 32) (i : Reg) (v : List Bool) (h : m i=[]) :
    emptyAt (Function.update m i v) i=m := by
  unfold emptyAt
  rw [update_over,← h,replaced]

lemma valid_offsets (s : List Slot) (i : ℕ) (hi : i∈s.map slotVal) : i ≤ 11 := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact (slotCode j).isLt.le

lemma small_fan (b s : Bool) : (offsets b s).length ≤ 5 := by cases b <;> cases s <;> decide
lemma small_tail (b : Bool) : ((tailLocal b).map slotVal).length ≤ 5 := by cases b <;> decide

lemma emit_many_bound (a : Reg) (ac : a ≠ codeNat) (at' : a ≠ temp) (ao : a ≠ reverseOut)
    (m : Store 32) (n K : ℕ) (xs : List ℕ) (ha : m a=unary n) (h : Clean m)
    (hn : n ≤ K) (hs : xs.length ≤ 5) (hx : ∀ i∈xs,i ≤ 11) :
    Bounded (writeMany a xs) m (appendOut m (xs.map (n+·))) (1300*(K+1)) := by
  refine (write_many_run a ac at' ao m n 11 xs ha (h _ (by decide)) (h _ (by decide)) (h _ (by decide))
    (h _ (by decide)) hx).weaken ?_
  have z := Nat.mul_le_mul_left (25*n+21*11+7) hs
  omega

def fanNums (blue side : Bool) (e u a : ℕ) : List ℕ :=
  if u=a then (offsets blue side).map (e+·) else []

def cellNums (blue : Bool) (e u v a : ℕ) : List ℕ :=
  fanNums blue false e u a++fanNums blue true e v a

lemma choose_fan_run (blue side : Bool) (s : Reg) (hA : s ≠ eqA) (hT : s ≠ temp)
    (m : Store 32) (u a e K : ℕ) (hs : m s=unary u) (ht : m target=unary a)
    (he : m edgeBase=unary e) (h : Clean m) (hU : u ≤ K) (hA' : a ≤ K) (hE : e ≤ K) :
    Bounded (equality s target (writeMany edgeBase (offsets blue side)) nop) m
      (appendOut m (fanNums blue side e u a)) (1340*(K+1)) := by
  have hy := emit_many_bound edgeBase (by decide) (by decide) (by decide) m e K _ he h hE
    (small_fan blue side) (valid_offsets (fanLocal blue side))
  have hn : Bounded nop m m (1300*(K+1)) := (Bounded.one m .nop).weaken (by omega)
  have hs' := equality_run s target m _ m u a _ _ nop hA hT (by decide) (by decide) (by decide) hs ht
    (h _ (by decide)) (h _ (by decide)) (h _ (by decide)) (h _ (by decide)) hy hn
  have E : (if u=a then appendOut m ((offsets blue side).map (e+·)) else m) =
      appendOut m (fanNums blue side e u a) := by
    by_cases ha : u=a <;> simp [fanNums,ha,append_out_nil]
  rw [E] at hs'
  exact hs'.weaken (by omega)

def cellState (m : Store 32) (out : List ℕ) (e : ℕ) : Store 32 :=
  Function.update (appendOut m out) edgeBase (unary e)

lemma active_cell_run (blue : Bool) (m : Store 32) (u v a e K : ℕ)
    (hu : m uVal=unary u) (hv : m vVal=unary v) (ha : m target=unary a) (he : m edgeBase=unary e)
    (h : Clean m) (hU : u ≤ K) (hV : v ≤ K) (hA : a ≤ K) (hE : e ≤ K) :
    Bounded (activeCell blue) m (cellState m (cellNums blue e u v a) (e+11)) (2700*(K+1)) := by
  let A := appendOut m (fanNums blue false e u a)
  have h₁ := choose_fan_run blue false uVal (by decide) (by decide) m u a e K hu ha he h hU hA hE
  have h₂ := choose_fan_run blue true vVal (by decide) (by decide) A v a e K
    ((append_out_other _ _ (by decide)).trans hv) ((append_out_other _ _ (by decide)).trans ha)
    ((append_out_other _ _ (by decide)).trans he) (clean_out _ h _) hV hA hE
  unfold A at h₂
  rw [append_out_cat] at h₂
  let B := appendOut m (cellNums blue e u v a)
  have h₃ := fill_n (show B edgeBase=unary e from (append_out_other _ _ (by decide)).trans he) 11
  exact (h₁.seq (h₂.seq (h₃.seq (block_nil_run _)))).weaken (by omega)

def oneCell (blue b : Bool) (e u v a : ℕ) : List ℕ :=
  if b then cellNums blue e u v a else []

def pairState (m : Store 32) (out : List ℕ) (bits : List Bool) (v vl e : ℕ) : Store 32 :=
  store3 (cellState m out e) bitScan vLeft vVal bits (unary vl) (unary v)

set_option maxRecDepth 3000 in
lemma pair_run (blue : Bool) (m : Store 32) (bits : List Bool) (u v vl a e K : ℕ)
    (hb : m bitScan=bits) (hu : m uVal=unary u) (hv : m vVal=unary v)
    (hl : m vLeft=unary (vl+1)) (ha : m target=unary a) (he : m edgeBase=unary e)
    (h : Clean m) (hU : u ≤ K) (hV : v ≤ K) (hA : a ≤ K) (hE : e ≤ K) :
    Bounded (pairRun blue) m
      (pairState m (oneCell blue (bits.headD false) e u v a) bits.tail (v+1) vl (e+11*(bits.headD false).toNat))
      (2710*(K+1)) := by
  let w := oneCell blue (bits.headD false) e u v a
  let b := e+11*(bits.headD false).toNat
  let D := cellState m w b
  have hB : (Test.high bitScan).run m=bits.headD false := by simp [Test.run,hb]
  have hD : Bounded (.choose (.high bitScan) (activeCell blue) nop) m D (2700*(K+1)+1) := by
    cases hG : bits.headD false with
    | true =>
      have ht := active_cell_run blue m u v a e K hu hv ha he h hU hV hA hE
      simpa only [D,w,b,oneCell,hG,Bool.true_eq,if_true,show true.toNat=1 by rfl,Nat.mul_one] using
        Bounded.yes (q := nop) (hB.trans hG) ht
    | false =>
      have eD : D=m := by
        simp only [D,w,b,hG,oneCell,Bool.false_eq_true,if_false,show false.toNat=0 by rfl,Nat.mul_zero,
          Nat.add_zero,append_out_nil,cellState,← he,replaced]
      rw [eD]
      exact (Bounded.no (hB.trans hG) (Bounded.one m .nop)).weaken (by omega)
  let E := Function.update D bitScan bits.tail
  let F := Function.update E vLeft (unary vl)
  have hE' : Bounded (pop bitScan) D E 1 := by
    simpa [E,D,cellState,Function.update_of_ne (show bitScan ≠ edgeBase by decide),
      append_out_other _ _ (show bitScan ≠ reverseOut by decide),hb] using popRun bitScan D
  have eL : E vLeft=unary (vl+1) := by
    simpa [E,D,cellState,Function.update_of_ne (show vLeft ≠ edgeBase by decide),
      Function.update_of_ne (show vLeft ≠ bitScan by decide),append_out_other _ _ (show vLeft ≠ reverseOut by decide)] using hl
  have fV : F vVal=unary v := by
    simpa [F,E,D,cellState,Function.update_of_ne (show vVal ≠ edgeBase by decide),
      Function.update_of_ne (show vVal ≠ vLeft by decide),Function.update_of_ne (show vVal ≠ bitScan by decide),
      append_out_other _ _ (show vVal ≠ reverseOut by decide)] using hv
  exact (hD.seq (hE'.seq ((cut_n eL).seq ((inc_n fV).seq (block_nil_run _))))).weaken (by omega)

def scanRow (blue : Bool) : Script :=
  block [pop uLeft,clone uLeft vLeft,clone uVal vVal,inc vVal,
    .loop (.present vLeft) (pairRun blue),cutAll vVal,inc uVal]

structure ScanAcc where
  pos : ℕ
  rest : List Bool
  written : List ℕ

def ScanAcc.step (p : ScanAcc) (blue : Bool) (u v a : ℕ) : ScanAcc :=
  let b := p.rest.headD false
  ⟨p.pos+11*b.toNat,p.rest.tail,p.written++oneCell blue b p.pos u v a⟩

def ScanAcc.capacity (p : ScanAcc) : ℕ := p.pos+11*p.rest.count true

lemma step_capacity (p : ScanAcc) (blue : Bool) (u v a : ℕ) :
    (p.step blue u v a).capacity=p.capacity := by
  rcases p with ⟨j,R,X⟩
  cases R with
  | nil => simp [ScanAcc.step,ScanAcc.capacity]
  | cons b R => cases b <;> simp [ScanAcc.step,ScanAcc.capacity,List.count_cons,Nat.mul_add] <;> omega

def cols (blue : Bool) (a u : ℕ) : ℕ  →  ℕ  →  ScanAcc  →  ScanAcc
  | 0,_,p => p
  | l+1,v,p => cols blue a u l (v+1) (p.step blue u v a)

lemma cols_capacity (blue : Bool) (a u v l : ℕ) (p : ScanAcc) :
    (cols blue a u l v p).capacity=p.capacity := by
  induction l generalizing v p with
  | zero => rfl
  | succ l ih => rw [cols,ih,step_capacity]

def RState (m : Store 32) (p : ScanAcc) (u ul v vl : ℕ) : Store 32 :=
  Function.update (Function.update (pairState m p.written p.rest v vl p.pos) uVal (unary u)) uLeft (unary ul)

lemma RState_clean (m : Store 32) (h : Clean m) (p : ScanAcc) (u ul v vl : ℕ) :
    Clean (RState m p u ul v vl) := by
  unfold RState pairState cellState store3
  repeat' apply clean_upd
  · exact h
  all_goals decide

lemma RState_u (m : Store 32) (p : ScanAcc) (u ul v vl : ℕ) :
    RState m p u ul v vl uVal=unary u := by simp [RState,uVal,uLeft]
lemma RState_ul (m : Store 32) (p : ScanAcc) (u ul v vl : ℕ) :
    RState m p u ul v vl uLeft=unary ul := Function.update_self _ _ _
lemma RState_v (m : Store 32) (p : ScanAcc) (u ul v vl : ℕ) :
    RState m p u ul v vl vVal=unary v := by simp [RState,pairState,store3,uLeft,uVal,vVal]
lemma RState_vl (m : Store 32) (p : ScanAcc) (u ul v vl : ℕ) :
    RState m p u ul v vl vLeft=unary vl := by simp [RState,pairState,store3,uLeft,uVal,vVal,vLeft]
lemma RState_e (m : Store 32) (p : ScanAcc) (u ul v vl : ℕ) :
    RState m p u ul v vl edgeBase=unary p.pos := by
  simp [RState,pairState,cellState,store3,uLeft,uVal,vVal,vLeft,bitScan,edgeBase]
lemma RState_b (m : Store 32) (p : ScanAcc) (u ul v vl : ℕ) :
    RState m p u ul v vl bitScan=p.rest := by simp [RState,pairState,store3,uLeft,uVal,vVal,vLeft,bitScan]
lemma RState_a (m : Store 32) (p : ScanAcc) (u ul v vl : ℕ) :
    RState m p u ul v vl target=m target := by
  simp [RState,pairState,cellState,store3,appendOut,uLeft,uVal,vVal,vLeft,bitScan,edgeBase,reverseOut,target]

set_option maxRecDepth 3000 in
lemma pair_state_step (m : Store 32) (p : ScanAcc) (blue : Bool) (u ul v vl a : ℕ) :
    pairState (RState m p u ul v (vl+1)) (oneCell blue (p.rest.headD false) p.pos u v a) p.rest.tail
      (v+1) vl (p.pos+11*(p.rest.headD false).toNat) = RState m (p.step blue u v a) u ul (v+1) vl := by
  simp only [RState,pairState,cellState,store3,ScanAcc.step,append_out_update _ _ _ (show uLeft ≠ reverseOut by decide),
    append_out_update _ _ _ (show uVal ≠ reverseOut by decide),append_out_update _ _ _ (show vVal ≠ reverseOut by decide),
    append_out_update _ _ _ (show vLeft ≠ reverseOut by decide),append_out_update _ _ _ (show bitScan ≠ reverseOut by decide),
    append_out_update _ _ _ (show edgeBase ≠ reverseOut by decide),append_out_cat]
  funext i
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | (subst_vars; simp_all [uVal,uLeft,vVal,vLeft,bitScan,edgeBase])

lemma cols_run (blue : Bool) (m : Store 32) (p : ScanAcc) (a u ul v l K : ℕ) (h : Clean m)
    (ha : m target=unary a) (hA : a ≤ K) (hU : u ≤ K) (hV : v+l ≤ K) (hK : p.capacity ≤ K) :
    Bounded (.loop (.present vLeft) (pairRun blue)) (RState m p u ul v l)
      (RState m (cols blue a u l v p) u ul (v+l) 0) ((2710*(K+1)+1)*l+1) := by
  induction l generalizing p v with
  | zero =>
    simp only [cols,Nat.add_zero,Nat.mul_zero,zero_add]
    exact Bounded.stop (by simp [Test.run,RState_vl,unary])
  | succ l ih =>
    let S := RState m p u ul v (l+1)
    have hb := pair_run blue S p.rest u v l a p.pos K (RState_b ..) (RState_u ..) (RState_v ..) (RState_vl ..)
      ((RState_a ..).trans ha) (RState_e ..) (RState_clean m h p u ul v (l+1)) hU (by omega) hA
      (by unfold ScanAcc.capacity at hK; omega)
    change Bounded _ _ (pairState (RState m p u ul v (l+1)) _ _ _ _ _) _ at hb
    rw [pair_state_step] at hb
    have hR := ih (p.step blue u v a) (v+1) (by omega) ((step_capacity ..).le.trans hK)
    have hT : (Test.present vLeft).run S=true := present_cons _ _ true _ (RState_vl ..)
    rw [cols]
    rw [show v+(l+1)=v+1+l by omega]
    exact (Bounded.loop hT hb hR).weaken (by simp only [Nat.mul_succ]; omega)

def rows (blue : Bool) (a : ℕ) : ℕ  →  ℕ  →  ScanAcc  →  ScanAcc
  | 0,_,p => p
  | l+1,u,p => rows blue a l (u+1) (cols blue a u l (u+1) p)

lemma rows_capacity (blue : Bool) (a u l : ℕ) (p : ScanAcc) :
    (rows blue a l u p).capacity=p.capacity := by
  induction l generalizing u p with
  | zero => rfl
  | succ l ih => rw [rows,ih,cols_capacity]

def scan (blue : Bool) : Script :=
  block [clone vertices uLeft,clone input bitScan,.loop (.present uLeft) (scanRow blue),
    shut [uVal,edgeBase,bitScan]]

lemma RState_set_u (m : Store 32) (p : ScanAcc) (u ul v vl a : ℕ) :
    Function.update (RState m p u ul v vl) uVal (unary a)=RState m p a ul v vl := by
  simp only [RState]
  rw [update_cross _ uLeft uVal _ _ (by decide),update_over]
lemma RState_set_ul (m : Store 32) (p : ScanAcc) (u ul v vl a : ℕ) :
    Function.update (RState m p u ul v vl) uLeft (unary a)=RState m p u a v vl := by
  simp only [RState,update_over]
lemma RState_set_v (m : Store 32) (p : ScanAcc) (u ul v vl a : ℕ) :
    Function.update (RState m p u ul v vl) vVal (unary a)=RState m p u ul a vl := by
  simp only [RState,pairState,store3]
  rw [update_cross _ uLeft vVal _ _ (by decide),update_cross _ uVal vVal _ _ (by decide),update_over]
lemma RState_set_vl (m : Store 32) (p : ScanAcc) (u ul v vl a : ℕ) :
    Function.update (RState m p u ul v vl) vLeft (unary a)=RState m p u ul v a := by
  simp only [RState,pairState,store3]
  rw [update_cross _ uLeft vLeft _ _ (by decide),update_cross _ uVal vLeft _ _ (by decide),
    update_cross _ vVal vLeft _ _ (by decide),update_over]

lemma scan_row_run (blue : Bool) (m : Store 32) (p : ScanAcc) (u l a K : ℕ) (h : Clean m)
    (ha : m target=unary a) (hA : a ≤ K) (hV : u+1+l ≤ K) (hK : p.capacity ≤ K) :
    Bounded (scanRow blue) (RState m p u (l+1) 0 0) (RState m (cols blue a u l (u+1) p) (u+1) l 0 0)
      (2750*(K+1)^2) := by
  let A := RState m p u l 0 0
  let B := RState m p u l 0 l
  let C := RState m p u l u l
  let D := RState m p u l (u+1) l
  have hA' := cut_n (RState_ul m p u (l+1) 0 0)
  rw [RState_set_ul] at hA'
  have hB' := clone_into uLeft vLeft (RState m p u l 0 0) (by decide) (by decide) (by decide)
    (RState_clean m h p u l 0 0 _ (by decide)) (RState_vl ..)
  rw [RState_ul,unary_len,RState_set_vl] at hB'
  have hC' := clone_into uVal vVal (RState m p u l 0 l) (by decide) (by decide) (by decide)
    (RState_clean m h p u l 0 l _ (by decide)) (RState_v ..)
  rw [RState_u,unary_len,RState_set_v] at hC'
  have hD := inc_n (RState_v m p u l u l)
  rw [RState_set_v] at hD
  let q := cols blue a u l (u+1) p
  let E := RState m q u l (u+1+l) 0
  have hE := cols_run blue m p a u l (u+1) l K h ha hA (by omega) hV hK
  have hF := clear_spec vVal E
  change Bounded _ _ (Function.update E vVal (unary 0)) _ at hF
  unfold E at hF
  rw [RState_v,unary_len,RState_set_v] at hF
  have hG := inc_n (RState_u m q u l 0 0)
  rw [RState_set_u] at hG
  have H := hA'.seq (hB'.seq (hC'.seq (hD.seq (hE.seq (hF.seq (hG.seq (block_nil_run _)))))))
  have hl : l ≤ K := by omega
  have hC' := Nat.mul_le_mul_left (2710*(K+1)+1) hl
  exact H.weaken (by nlinarith)

lemma rows_run (blue : Bool) (m : Store 32) (p : ScanAcc) (u l a K : ℕ) (h : Clean m)
    (ha : m target=unary a) (hA : a ≤ K) (hN : u+l ≤ K) (hK : p.capacity ≤ K) :
    Bounded (.loop (.present uLeft) (scanRow blue)) (RState m p u l 0 0)
      (RState m (rows blue a l u p) (u+l) 0 0 0) ((2750*(K+1)^2+1)*l+1) := by
  induction l generalizing p u with
  | zero =>
    simp only [rows,Nat.add_zero,Nat.mul_zero,zero_add]
    exact Bounded.stop (by simp [Test.run,RState_ul,unary])
  | succ l ih =>
    have hA' := scan_row_run blue m p u l a K h ha hA (by omega) hK
    have hR := ih (cols blue a u l (u+1) p) (u+1) (by omega) ((cols_capacity ..).le.trans hK)
    have hT := present_cons uLeft _ true _ (RState_ul m p u (l+1) 0 0)
    rw [rows,show u+(l+1)=u+1+l by omega]
    exact (Bounded.loop hT hA' hR).weaken (by simp only [Nat.mul_succ]; omega)

def ScanClean (m : Store 32) : Prop := ∀ i∈[uVal,uLeft,vVal,vLeft,bitScan,edgeBase],m i=[]

lemma reset_state (m : Store 32) (h : ScanClean m) (p : ScanAcc) (n : ℕ) :
    emptyAt (emptyAt (emptyAt (RState m p n 0 0 0) uVal) edgeBase) bitScan=appendOut m p.written := by
  have hb := h bitScan (by decide)
  have he := h edgeBase (by decide)
  have hu := h uVal (by decide)
  have hl := h uLeft (by decide)
  have hv := h vVal (by decide)
  have hk := h vLeft (by decide)
  funext i
  simp only [RState,pairState,cellState,store3,emptyAt,appendOut,Function.update_apply,show unary 0=[] by rfl]
  split_ifs <;> first | rfl | (subst_vars; simp_all [uVal,uLeft,vVal,vLeft,bitScan,edgeBase,reverseOut])

lemma scan_init (m : Store 32) (h : ScanClean m) (bits : List Bool) (n : ℕ) :
    Function.update (Function.update m uLeft (unary n)) bitScan bits=
      RState m ⟨0,bits,[]⟩ 0 n 0 0 := by
  have he := h edgeBase (by decide)
  have hu := h uVal (by decide)
  have hv := h vVal (by decide)
  have hk := h vLeft (by decide)
  funext i
  simp only [RState,pairState,cellState,store3,append_out_nil,Function.update_apply,show unary 0=[] by rfl]
  split_ifs <;> first | rfl | (subst_vars; simp_all [uVal,uLeft,vVal,vLeft,bitScan,edgeBase])

lemma scan_run (blue : Bool) (m : Store 32) (bits : List Bool) (n a K : ℕ)
    (hb : m input=bits) (hn : m vertices=unary n) (ha : m target=unary a)
    (h : Clean m) (hC : ScanClean m) (hN : n ≤ K) (hA : a ≤ K) (hL : bits.length ≤ K)
    (hE : 11*bits.count true ≤ K) :
    Bounded (scan blue) m (appendOut m (rows blue a n 0 ⟨0,bits,[]⟩).written)
      (2800*(K+1)^3) := by
  let A := Function.update m uLeft (unary n)
  let p : ScanAcc := ⟨0,bits,[]⟩
  let q := rows blue a n 0 p
  let Z := RState m q n 0 0 0
  have h₁ := clone_into vertices uLeft m (by decide) (by decide) (by decide) (h _ (by decide)) (hC _ (by decide))
  rw [hn,unary_len] at h₁
  have aT : A temp=[] := by simpa [A,temp,uLeft] using h temp (by decide)
  have aB : A bitScan=[] := by simpa [A,bitScan,uLeft] using hC bitScan (by decide)
  have h₂ := clone_into input bitScan A (by decide) (by decide) (by decide) aT aB
  have ai : A input=bits := by simpa [A,input,uLeft] using hb
  rw [ai] at h₂
  change Bounded _ _ (Function.update (Function.update m uLeft (unary n)) bitScan bits) _ at h₂
  rw [scan_init m hC] at h₂
  have h₃ := rows_run blue m p 0 n a K h ha hA (by omega) (by simpa [p,ScanAcc.capacity] using hE)
  simp only [Nat.zero_add] at h₃
  let X := emptyAt Z uVal
  let Y := emptyAt X edgeBase
  have h₄ : Bounded (cutAll uVal) Z X (2*n+1) := by
    simpa [X,Z,RState_u,unary_len] using clear_spec uVal Z
  have h₅ : Bounded (cutAll edgeBase) X Y (2*q.pos+1) := by
    have he : X edgeBase=unary q.pos := by
      simpa [X,emptyAt,Function.update_of_ne (show edgeBase ≠ uVal by decide)] using RState_e m q n 0 0 0
    simpa only [Y,he,unary_len] using clear_spec edgeBase X
  have h₆ : Bounded (cutAll bitScan) Y (appendOut m q.written) (2*q.rest.length+1) := by
    have he : Y bitScan=q.rest := by
      simpa [Y,X,emptyAt,Function.update_of_ne (show bitScan ≠ uVal by decide),
        Function.update_of_ne (show bitScan ≠ edgeBase by decide)] using RState_b m q n 0 0 0
    have h' := clear_spec bitScan Y
    rw [he,show emptyAt Y bitScan=appendOut m q.written from reset_state m hC q n] at h'
    exact h'
  have hp := rows_capacity blue a 0 n p
  have hQ : q.pos ≤ K := by
    change q.capacity=p.capacity at hp
    simp only [ScanAcc.capacity,p,Nat.zero_add] at hp
    omega
  have boundsCols (l u v : ℕ) (p : ScanAcc) :
      (cols blue a u l v p).rest.length ≤ p.rest.length := by
    induction l generalizing v p with
    | zero => rfl
    | succ l ih => rw [cols]; exact (ih ..).trans (by simp [ScanAcc.step,List.length_tail])
  have boundsRows (l u : ℕ) (p : ScanAcc) : (rows blue a l u p).rest.length ≤ p.rest.length := by
    induction l generalizing u p with
    | zero => rfl
    | succ l ih => rw [rows]; exact (ih ..).trans (boundsCols ..)
  have hL' : q.rest.length ≤ K := (boundsRows ..).trans hL
  have hMul := Nat.mul_le_mul_left (2750*(K+1)^2+1) hN
  have hDone := block_nil_run (appendOut m q.written)
  have H := h₁.seq (h₂.seq (h₃.seq ((h₄.seq (h₅.seq (h₆.seq hDone))).seq hDone)))
  exact H.weaken (by nlinarith)

def processVertex (blue : Bool) : Script :=
  block [writeMany frameBase [0,1],scan blue,writeMany frameBase [2,3],
    fillTrue frameBase 4,inc target,pop todoVertices]

def processTail (blue : Bool) : Script :=
  block [writeMany edgeBase ((tailLocal blue).map slotVal),fillTrue edgeBase 11,pop tailCount]

def vertexWord (blue : Bool) (x : List Bool) (n f a : ℕ) : List ℕ :=
  [f,f+1]++(rows blue a n 0 ⟨0,x,[]⟩).written++[f+2,f+3]

def vertexWords (blue : Bool) (x : List Bool) (n W : ℕ) : ℕ  →  ℕ  →  List ℕ
  | 0,_ => []
  | l+1,a => vertexWord blue x n (W+4*a) a ++ vertexWords blue x n W l (a+1)

def frameState (m : Store 32) (out : List ℕ) (f a l : ℕ) : Store 32 :=
  store3 (appendOut m out) frameBase target todoVertices (unary f) (unary a) (unary l)

lemma vertex_run (blue : Bool) (m : Store 32) (x : List Bool) (n f a l K : ℕ)
    (hi : m input=x) (hn : m vertices=unary n) (hf : m frameBase=unary f) (ha : m target=unary a)
    (hl : m todoVertices=unary (l+1)) (h : Clean m) (hC : ScanClean m)
    (hN : n ≤ K) (hF : f ≤ K) (hA : a ≤ K) (hX : x.length ≤ K) (hE : 11*x.count true ≤ K) :
    Bounded (processVertex blue) m (frameState m (vertexWord blue x n f a) (f+4) (a+1) l) (6000*(K+1)^3) := by
  let A := appendOut m [f,f+1]
  have hb := emit_many_bound frameBase (by decide) (by decide) (by decide) m f K [0,1] hf h hF
    (by decide) (by intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega)
  change Bounded _ _ A _ at hb
  have h' : ScanClean A := by
    intro i hi
    have e : i ≠ reverseOut := by
      intro e
      subst i
      exact (by decide : reverseOut∉[uVal,uLeft,vVal,vLeft,bitScan,edgeBase]) hi
    exact (append_out_other _ _ e).trans (hC i hi)
  let P := (rows blue a n 0 ⟨0,x,[]⟩).written
  let B := appendOut A P
  have hd : Bounded (scan blue) A B (2800*(K+1)^3) :=
    scan_run blue A x n a K ((append_out_other _ _ (by decide)).trans hi)
      ((append_out_other _ _ (by decide)).trans hn) ((append_out_other _ _ (by decide)).trans ha)
      (clean_out _ h _) h' hN hA hX hE
  have Bget {i : Reg} (e : i ≠ reverseOut) : B i=m i :=
    (append_out_other _ _ e).trans (append_out_other _ _ e)
  let C := appendOut B [f+2,f+3]
  have he : Bounded (writeMany frameBase [2,3]) B C (1300*(K+1)) :=
    emit_many_bound frameBase (by decide) (by decide) (by decide) B f K [2,3] ((Bget (by decide)).trans hf)
      (clean_out _ (clean_out _ h _) _) hF (by decide)
      (by intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega)
  have Cget {i : Reg} (e : i ≠ reverseOut) : C i=m i := (append_out_other _ _ e).trans (Bget e)
  let D := Function.update C frameBase (unary (f+4))
  let E := Function.update D target (unary (a+1))
  have hD : Bounded (fillTrue frameBase 4) C D 5 := fill_n ((Cget (by decide)).trans hf) 4
  have dA : D target=unary a := by
    rw [show D target=C target from Function.update_of_ne (by decide) _ _]
    exact (Cget (by decide)).trans ha
  have hF' : Bounded (inc target) D E 1 := inc_n dA
  have eL : E todoVertices=unary (l+1) := by
    simp only [E,D,Function.update_of_ne (show todoVertices ≠ target by decide),
      Function.update_of_ne (show todoVertices ≠ frameBase by decide)]
    exact (Cget (by decide)).trans hl
  have hG := cut_n eL
  have eC : C=appendOut m (vertexWord blue x n f a) := by simp only [C,B,A,P,vertexWord,append_out_cat,List.append_assoc]
  rw [show Function.update E todoVertices (unary l)=frameState m (vertexWord blue x n f a) (f+4) (a+1) l by
    simp only [E,D,eC,frameState,store3]] at hG
  have H := hb.seq (hd.seq (he.seq (hD.seq (hF'.seq (hG.seq (block_nil_run _))))))
  have hP : K+1 ≤ (K+1)^3 := by
    calc
      K+1 = (K+1)^1 := (pow_one _).symm
      _  ≤  _ := Nat.pow_le_pow_right (by omega) (by decide)
  exact H.weaken (by omega)

lemma frameState_clean (m : Store 32) (h : Clean m) (w : List ℕ) (f a l : ℕ) :
    Clean (frameState m w f a l) := by
  unfold frameState store3
  repeat' apply clean_upd
  · exact h
  all_goals decide

lemma frameState_other (m : Store 32) (w : List ℕ) (f a l : ℕ) {i : Reg}
    (hi : i∉[frameBase,target,todoVertices,reverseOut]) : frameState m w f a l i=m i := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  simp only [frameState,store3,Function.update_of_ne hi.1,Function.update_of_ne hi.2.1,
    Function.update_of_ne hi.2.2.1,append_out_other _ _ hi.2.2.2]

lemma frameState_cat (m : Store 32) (w w' : List ℕ) (f a l g c k : ℕ) :
    frameState (frameState m w f a l) w' g c k=frameState m (w++w') g c k := by
  simp only [frameState,store3,append_out_update _ _ _ (show frameBase ≠ reverseOut by decide),
    append_out_update _ _ _ (show target ≠ reverseOut by decide),
    append_out_update _ _ _ (show todoVertices ≠ reverseOut by decide),append_out_cat]
  funext i
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | (subst_vars; simp_all [frameBase,target,todoVertices])

lemma frame_loop_run (blue : Bool) (m : Store 32) (x : List Bool) (w : List ℕ) (n W a l K : ℕ)
    (hi : m input=x) (hn : m vertices=unary n) (h : Clean m) (hC : ScanClean m)
    (hN : n ≤ K) (hF : W+4*(a+l) ≤ K) (hA : a+l ≤ K) (hX : x.length ≤ K) (hE : 11*x.count true ≤ K) :
    Bounded (.loop (.present todoVertices) (processVertex blue)) (frameState m w (W+4*a) a l)
      (frameState m (w++vertexWords blue x n W l a) (W+4*(a+l)) (a+l) 0) ((6000*(K+1)^3+1)*l+1) := by
  induction l generalizing a w with
  | zero =>
    simp only [vertexWords,List.append_nil,Nat.add_zero,Nat.mul_zero,zero_add]
    exact Bounded.stop (by simp [Test.run,frameState,store3,unary])
  | succ l ih =>
    let f := W+4*a
    let Z := frameState m w f a (l+1)
    have zI : Z input=x := (frameState_other _ _ _ _ _ (by decide)).trans hi
    have zN : Z vertices=unary n := (frameState_other _ _ _ _ _ (by decide)).trans hn
    have zF : Z frameBase=unary f := by simp [Z,frameState,store3,frameBase,target,todoVertices]
    have zA : Z target=unary a := by simp [Z,frameState,store3,target,todoVertices]
    have zL : Z todoVertices=unary (l+1) := by simp [Z,frameState,store3]
    have zC : ScanClean Z := by
      intro i hi
      have hj : i∉[frameBase,target,todoVertices,reverseOut] := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (frameState_other _ _ _ _ _ hj).trans (hC i (by simpa using hi))
    have h₁ := vertex_run blue Z x n f a l K zI zN zF zA zL (frameState_clean m h w f a (l+1)) zC hN
      (by dsimp [f]; omega) (by omega) hX hE
    change Bounded _ _ (frameState (frameState m w f a (l+1)) _ _ _ _) _ at h₁
    rw [frameState_cat,show f+4=W+4*(a+1) by dsimp [f]; omega] at h₁
    have h₂ := ih (w++vertexWord blue x n f a) (a+1) (by omega) (by omega)
    rw [vertexWords,← List.append_assoc,show a+(l+1)=a+1+l by omega]
    exact (Bounded.loop (present_cons _ _ true _ zL) h₁ h₂).weaken (by simp only [Nat.mul_succ]; omega)

def tailNums (blue : Bool) (f : ℕ) := ((tailLocal blue).map slotVal).map (f+·)

def tailWords (blue : Bool) : ℕ  →  ℕ  →  List ℕ
  | 0,_ => []
  | l+1,j => tailNums blue (11*j) ++ tailWords blue l (j+1)

def tailState (m : Store 32) (w : List ℕ) (f l : ℕ) : Store 32 :=
  Function.update (cellState m w f) tailCount (unary l)

lemma tail_run (blue : Bool) (m : Store 32) (f l K : ℕ) (h : Clean m)
    (he : m edgeBase=unary f) (hl : m tailCount=unary (l+1)) (hf : f ≤ K) :
    Bounded (processTail blue) m (tailState m (tailNums blue f) (f+11) l) (1330*(K+1)) := by
  let A := appendOut m (tailNums blue f)
  have h₁ : Bounded (writeMany edgeBase ((tailLocal blue).map slotVal)) m A (1300*(K+1)) :=
    emit_many_bound edgeBase (by decide) (by decide) (by decide) m f K _ he h hf (small_tail blue)
      (valid_offsets (tailLocal blue))
  have h₂ := fill_n (show A edgeBase=unary f from (append_out_other _ _ (by decide)).trans he) 11
  let B := cellState m (tailNums blue f) (f+11)
  have bL : B tailCount=unary (l+1) := by
    simp only [B,cellState,Function.update_of_ne (show tailCount ≠ edgeBase by decide),
      append_out_other _ _ (show tailCount ≠ reverseOut by decide),hl]
  exact (h₁.seq (h₂.seq ((cut_n bL).seq (block_nil_run _)))).weaken (by omega)

lemma tail_loop_run (blue : Bool) (m : Store 32) (w : List ℕ) (j l K : ℕ)
    (h : Clean m) (hK : 11*(j+l) ≤ K) :
    Bounded (.loop (.present tailCount) (processTail blue)) (tailState m w (11*j) l)
      (tailState m (w++tailWords blue l j) (11*(j+l)) 0) ((1330*(K+1)+1)*l+1) := by
  induction l generalizing j w with
  | zero =>
    simp only [tailWords,List.append_nil,Nat.add_zero,Nat.mul_zero,zero_add]
    exact Bounded.stop (by simp [Test.run,tailState,unary])
  | succ l ih =>
    let Z := tailState m w (11*j) (l+1)
    have zE : Z edgeBase=unary (11*j) := by simp [Z,tailState,cellState,edgeBase,tailCount]
    have zL : Z tailCount=unary (l+1) := by simp [Z,tailState]
    have zC : Clean Z :=
      clean_upd _ (clean_upd _ (clean_out _ h _) edgeBase (by decide) _) tailCount (by decide) _
    have ha := tail_run blue Z (11*j) l K zC zE zL (by omega)
    have E : tailState Z (tailNums blue (11*j)) (11*j+11) l=
        tailState m (w++tailNums blue (11*j)) (11*(j+1)) l := by
      rw [show 11*(j+1)=11*j+11 by omega]
      simp only [Z,tailState,cellState,append_out_update _ _ _ (show edgeBase ≠ reverseOut by decide),
        append_out_update _ _ _ (show tailCount ≠ reverseOut by decide),append_out_cat]
      funext i
      simp only [Function.update_apply]
      split_ifs <;> first | rfl | (subst_vars; simp_all [edgeBase,tailCount])
    rw [E] at ha
    have hb := ih (w++tailNums blue (11*j)) (j+1) (by omega)
    rw [tailWords,← List.append_assoc,show j+(l+1)=j+1+l by omega]
    exact (Bounded.loop (present_cons _ _ true _ zL) ha hb).weaken (by simp only [Nat.mul_succ]; omega)

def writeOrder (blue : Bool) : Script :=
  block [clone wideEdges frameBase,clone vertices todoVertices,
    .loop (.present todoVertices) (processVertex blue),shut [target,frameBase],
    clone numEdges tailCount,.loop (.present tailCount) (processTail blue),cutAll edgeBase,
    .edit (.put reverseOut false)]

def code : Script :=
  block [readNumber,measureEdges,writeOrder false,writeOrder true,moveAll reverseOut result,
    shut [input,vertices,lengthCap,numEdges,wideEdges]]

def eraseRegs (m : Store 32) (rs : List Reg) : Store 32 := rs.foldl emptyAt m

lemma erase_apply (m : Store 32) (rs : List Reg) (i : Reg) :
    eraseRegs m rs i=(if i∈rs then [] else m i) := by
  induction rs generalizing m with
  | nil => simp [eraseRegs]
  | cons j rs ih =>
    change eraseRegs (emptyAt m j) rs i=_
    rw [ih]
    by_cases h : i∈rs <;> by_cases e : i=j <;> simp [h,e,emptyAt,Function.update_of_ne]

lemma shut_run (m : Store 32) (rs : List Reg) (K : ℕ) (h : ∀ i∈rs,(m i).length ≤ K) :
    Bounded (shut rs) m (eraseRegs m rs) ((2*K+1)*rs.length+1) := by
  induction rs generalizing m with
  | nil => exact Bounded.one m .nop
  | cons j rs ih =>
    have h₁ := (clear_spec j m).weaken (show 2*(m j).length+1 ≤ 2*K+1 by have := h j (by simp); omega)
    have h₂ := ih (emptyAt m j) (fun i hi => by
      by_cases e : i=j
      · subst i; simp [emptyAt]
      · simpa [emptyAt,Function.update_of_ne e] using h i (List.mem_cons_of_mem _ hi))
    exact (h₁.seq h₂).weaken (by simp only [List.length_cons,Nat.mul_succ]; omega)

def OrderClean (m : Store 32) : Prop := ∀ i∈[frameBase,target,todoVertices,edgeBase,tailCount],m i=[]

lemma empty_frame (m : Store 32) (w : List ℕ) (f a : ℕ) (h : OrderClean m) :
    eraseRegs (frameState m w f a 0) [target,frameBase]=appendOut m w := by
  have hf := h frameBase (by decide)
  have ha := h target (by decide)
  have hl := h todoVertices (by decide)
  funext i
  simp only [frameState,store3,erase_apply,appendOut,Function.update_apply,show unary 0=[] by rfl,
    List.mem_cons,List.not_mem_nil,or_false]
  split_ifs <;> first | rfl | (subst_vars; simp_all [frameBase,target,todoVertices,reverseOut] <;> aesop)

lemma frame_init (m : Store 32) (W n : ℕ) (h : OrderClean m) :
    Function.update (Function.update m frameBase (unary W)) todoVertices (unary n)=
      frameState m [] W 0 n := by
  have ha := h target (by decide)
  funext i
  simp only [frameState,store3,append_out_nil,Function.update_apply,show unary 0=[] by rfl]
  split_ifs <;> first | rfl | (subst_vars; simp_all [frameBase,target,todoVertices])

def orderLists (blue : Bool) (n : ℕ) (x : List Bool) : List ℕ :=
  vertexWords blue x n (11*x.count true) n 0++tailWords blue (x.count true) 0

def appendOrder (m : Store 32) (w : List ℕ) : Store 32 :=
  Function.update m reverseOut ((PEqualNP.CircuitLowerBounds.encodeList PEqualNP.CircuitLowerBounds.encodeNat w).reverse++m reverseOut)

lemma append_order_other (m : Store 32) (w : List ℕ) {i : Reg} (hi : i ≠ reverseOut) :
    appendOrder m w i=m i := Function.update_of_ne hi _ _

lemma append_order_run (m : Store 32) (w : List ℕ) :
    Bounded (.edit (.put reverseOut false)) (appendOut m w) (appendOrder m w) 1 := by
  have h := pushRun reverseOut false (appendOut m w)
  simpa [appendOut,appendOrder,chunk,PEqualNP.CircuitLowerBounds.encodeList,List.reverse_append,update_over]
    using h

set_option maxRecDepth 5000 in
lemma write_order_run (blue : Bool) (m : Store 32) (x : List Bool) (n K : ℕ)
    (hi : m input=x) (hn : m vertices=unary n) (he : m numEdges=unary (x.count true))
    (hw : m wideEdges=unary (11*x.count true)) (h : Clean m) (hS : ScanClean m) (hC : OrderClean m)
    (hK : 11*x.count true+4*n ≤ K) (hX : x.length ≤ K) :
    Bounded (writeOrder blue) m (appendOrder m (orderLists blue n x)) (8000*(K+1)^4) := by
  let e := x.count true
  let W := 11*e
  let A := Function.update m frameBase (unary W)
  let F := vertexWords blue x n W n 0
  let Z := frameState m F (W+4*n) n 0
  let B := appendOut m F
  have h₁ := clone_into wideEdges frameBase m (by decide) (by decide) (by decide) (h _ (by decide)) (hC _ (by decide))
  rw [hw,unary_len] at h₁
  have aT : A temp=[] := by simpa [A,temp,frameBase] using h temp (by decide)
  have aL : A todoVertices=[] := by simpa [A,todoVertices,frameBase] using hC todoVertices (by decide)
  have aN : A vertices=unary n := by simpa [A,vertices,frameBase] using hn
  have h₂ := clone_into vertices todoVertices A (by decide) (by decide) (by decide) aT aL
  rw [aN,unary_len] at h₂
  change Bounded _ _ (Function.update (Function.update m frameBase (unary W)) todoVertices (unary n)) _ at h₂
  rw [frame_init m W n hC] at h₂
  have hN : n ≤ K := by dsimp [e,W] at *; omega
  have hE : e ≤ K := by dsimp [e] at *; omega
  have hW : W ≤ K := by dsimp [W,e]; omega
  have hF : W+4*n ≤ K := hK
  have h₃ := frame_loop_run blue m x [] n W 0 n K hi hn h hS hN (by omega) (by omega) hX hW
  simp only [Nat.zero_add,Nat.mul_zero,Nat.add_zero,List.nil_append] at h₃
  have hs : ∀ i∈[target,frameBase],(Z i).length ≤ K := by
    intro i hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · simpa [Z,frameState,store3,target,todoVertices,unary_len] using hN
    · simpa [Z,frameState,store3,target,todoVertices,frameBase,unary_len] using hF
  have h₄ := shut_run Z [target,frameBase] K hs
  rw [show eraseRegs Z [target,frameBase]=B from empty_frame m F (W+4*n) n hC] at h₄
  have bT : B temp=[] := (append_out_other _ _ (by decide)).trans (h _ (by decide))
  have bL : B tailCount=[] := (append_out_other _ _ (by decide)).trans (hC _ (by decide))
  have bN : B numEdges=unary e := (append_out_other _ _ (by decide)).trans he
  have bE : B edgeBase=[] := (append_out_other _ _ (by decide)).trans (hC _ (by decide))
  have h₅ := clone_into numEdges tailCount B (by decide) (by decide) (by decide) bT bL
  have bb : Function.update B edgeBase []=B := bE ▸ replaced B edgeBase
  have hZ : Function.update B tailCount (unary e)=tailState B [] 0 e := by
    simp only [tailState,cellState,append_out_nil,show unary 0=[] by rfl,bb]
  rw [bN,unary_len,hZ] at h₅
  have h₆ := tail_loop_run blue B [] 0 e K (clean_out _ h _) (by omega)
  simp only [Nat.zero_add,Nat.mul_zero,List.nil_append] at h₆
  let T := tailWords blue e 0
  let Q := tailState B T W 0
  have qe : Q edgeBase=unary W := by simp [Q,tailState,cellState,edgeBase,tailCount]
  have O : emptyAt Q edgeBase=appendOut m (orderLists blue n x) := by
    simp only [Q,tailState,cellState,emptyAt,show unary 0=[] by rfl,update_cross _ tailCount edgeBase _ _ (by decide),
      update_over]
    have ep : appendOut B T edgeBase=[] := (append_out_other _ _ (by decide)).trans bE
    have dp : appendOut B T tailCount=[] := (append_out_other _ _ (by decide)).trans bL
    rw [show Function.update (appendOut B T) edgeBase []=appendOut B T from ep ▸ replaced _ _,
      show Function.update (appendOut B T) tailCount []=appendOut B T from dp ▸ replaced _ _]
    exact append_out_cat m F T
  have h₇ := clear_spec edgeBase Q
  rw [qe,unary_len,O] at h₇
  have h₈ := append_order_run m (orderLists blue n x)
  have H := h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq (h₆.seq (h₇.seq (h₈.seq (block_nil_run _))))))))
  have p₀ : 0 < (K+1)^3 := by positivity
  have p₁ : (6000*(K+1)^3+1)*n ≤ 6001*(K+1)^4 := by
    calc
      _  ≤  (6001*(K+1)^3)*(K+1) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have p₂ : (1330*(K+1)+1)*e ≤ 1331*(K+1)^4 := by
    calc
      _  ≤  (1331*(K+1))*(K+1) := Nat.mul_le_mul (by omega) (by omega)
      _ = 1331*(K+1)^2 := by ring
      _  ≤  _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have p₃ : K+1 ≤ (K+1)^4 := by
    calc
      _ = (K+1)^1 := (pow_one _).symm
      _  ≤  _ := Nat.pow_le_pow_right (by omega) (by decide)
  refine H.weaken ?_
  simp only [List.length_cons,List.length_nil]
  omega

lemma edit_growth (m : Store 32) (e : Edit 32) (i : Reg) :
    ((e.run m) i).length ≤ (m i).length+1 := by
  cases e <;> simp only [Edit.run,Function.update_apply] <;>
    (try split_ifs) <;> subst_vars <;> simp [List.length_tail] <;> omega

lemma run_growth {s : Script} {m t : Store 32} {k : ℕ} (h : Run s m t k) (i : Reg) :
    (t i).length ≤ (m i).length+k := by
  induction h with
  | one m e => exact edit_growth m e i
  | together _ _ i₁ i₂ => omega
  | yes _ _ i₁ => omega
  | no _ _ i₁ => omega
  | halt => omega
  | again _ _ _ i₁ i₂ => omega

lemma bounded_growth {s : Script} {m t : Store 32} {k : ℕ} (h : Bounded s m t k) (i : Reg) :
    (t i).length ≤ (m i).length+k := by
  obtain ⟨n,hN,h⟩ := h
  have := run_growth h i
  omega

def encodeOrders (x : List ℕ × List ℕ) : List Bool :=
  PEqualNP.CircuitLowerBounds.encodeList PEqualNP.CircuitLowerBounds.encodeNat x.1++
    PEqualNP.CircuitLowerBounds.encodeList PEqualNP.CircuitLowerBounds.encodeNat x.2

def reduction (a : ℕ × List Bool) : List ℕ × List ℕ :=
  let n := min (cap a.1 a.2) a.1
  (orderLists false n a.2,orderLists true n a.2)

def retained : List Reg := [input,vertices,lengthCap,numEdges,wideEdges]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
lemma whole_run (n : ℕ) (x : List Bool) :
    Bounded code (loadStore input (inputWord n x)) (loadStore result (encodeOrders (reduction (n,x))))
      (100000*(15*cap n x+1)^4) := by
  let L := cap n x
  let k := min L n
  let K := 15*L
  let e := x.count true
  let A := readStore n x
  let B := edgeStore A e
  let red := orderLists false k x
  let blue := orderLists true k x
  let C := appendOrder B red
  let D := appendOrder C blue
  let out := encodeOrders (reduction (n,x))
  have aI : A input=x := by simp [A,readStore,loadStore,input,vertices,lengthCap]
  have aV : A vertices=unary k := by simp [A,readStore,k,L]
  have aL : A lengthCap=unary L := by simp [A,readStore,vertices,lengthCap,L]
  have aZ {i : Reg} (h : i∉[input,vertices,lengthCap]) : A i=[] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    simp only [A,readStore,Function.update_of_ne h.2.1,Function.update_of_ne h.2.2,loadStore,if_neg h.1]
  have bI : B input=x := by simpa [B,edgeStore,wideEdges,numEdges,input] using aI
  have bV : B vertices=unary k := by simpa [B,edgeStore,wideEdges,numEdges,vertices] using aV
  have bL : B lengthCap=unary L := by simpa [B,edgeStore,wideEdges,numEdges,lengthCap] using aL
  have bE : B numEdges=unary e := by simp [B,edgeStore,wideEdges,numEdges]
  have bW : B wideEdges=unary (11*e) := by simp [B,edgeStore]
  have bZ (i : Reg) (h : i∉retained) : B i=[] := by
    simp only [retained,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    simp only [B,edgeStore,Function.update_of_ne h.2.2.2.1,Function.update_of_ne h.2.2.2.2]
    exact aZ (by simpa only [List.mem_cons,List.not_mem_nil,or_false,not_or] using And.intro h.1 (And.intro h.2.1 h.2.2.1))
  have bClean : Clean B := by
    intro i hi
    apply bZ i
    simp only [workRegs,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have sClean : ScanClean B := by
    intro i hi
    apply bZ i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have oClean : OrderClean B := by
    intro i hi
    apply bZ i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide
  have xL : x.length ≤ L := by simp [L,cap,inputWord]; omega
  have eL : e ≤ L := (show e ≤ x.length from List.count_le_length).trans xL
  have kL : k ≤ L := min_le_left _ _
  have hK : 11*e+4*k ≤ K := by omega
  have hX : x.length ≤ K := by omega
  have hA := read_number_run n x
  change Bounded readNumber _ A (60*(L+1)^2) at hA
  have hB := measure_edges_run A x aI (aZ (by decide)) (aZ (by decide)) (aZ (by decide)) (aZ (by decide)) (aZ (by decide))
  have hC := write_order_run false B x k K bI bV bE bW bClean sClean oClean hK hX
  have cq {i : Reg} (h : i ≠ reverseOut) : C i=B i := append_order_other _ _ h
  have cz (i : Reg) (h : i∉retained) (hn : i ≠ reverseOut) : C i=[] := (cq hn).trans (bZ i h)
  have cc : Clean C := by
    intro i hi
    have hm : i ≠ reverseOut := by
      intro e
      subst i
      exact (by decide : reverseOut∉workRegs) hi
    exact (cq hm).trans (bClean i hi)
  have sc : ScanClean C := by
    intro i hi
    have hm : i ≠ reverseOut := by
      intro e
      subst i
      exact (by decide : reverseOut∉[uVal,uLeft,vVal,vLeft,bitScan,edgeBase]) hi
    exact (cq hm).trans (sClean i hi)
  have oc : OrderClean C := by
    intro i hi
    have hm : i ≠ reverseOut := by
      intro e
      subst i
      exact (by decide : reverseOut∉[frameBase,target,todoVertices,edgeBase,tailCount]) hi
    exact (cq hm).trans (oClean i hi)
  have hD := write_order_run true C x k K ((cq (by decide)).trans bI) ((cq (by decide)).trans bV)
    ((cq (by decide)).trans bE) ((cq (by decide)).trans bW) cc sc oc hK hX
  have dO : D reverseOut=out.reverse := by
    simp [D,C,appendOrder,bZ reverseOut (by decide),out,reduction,red,blue,k,L,encodeOrders,List.reverse_append]
  have dq {i : Reg} (h : i ≠ reverseOut) : D i=B i := (append_order_other _ _ h).trans (cq h)
  have dR : D result=[] := (dq (by decide)).trans (bZ _ (by decide))
  let E := Function.update (emptyAt D reverseOut) result out
  have hE := move_spec reverseOut result (by decide) D
  rw [dO,dR,List.append_nil,List.reverse_reverse,List.length_reverse] at hE
  have eRead {i : Reg} (h : i ≠ reverseOut) (hr : i ≠ result) : E i=B i := by
    rw [show E i=D i by simp [E,emptyAt,Function.update_of_ne h,Function.update_of_ne hr]]
    exact dq h
  have hlen : ∀ i∈retained,(E i).length ≤ K := by
    intro i hi
    have ea : E i=B i := eRead (by intro h; subst i; exact (by decide : reverseOut∉retained) hi)
      (by intro h; subst i; exact (by decide : result∉retained) hi)
    rw [ea]
    simp only [retained,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · simpa [bI] using hX
    · simp only [bV,unary_len]; omega
    · simp only [bL,unary_len]; omega
    · simp only [bE,unary_len]; omega
    · simp only [bW,unary_len]; omega
  have hF := shut_run E retained K hlen
  have eq : eraseRegs E retained=loadStore result out := by
    funext i
    by_cases hr : i=result
    · subst i
      simp [erase_apply,show result∉retained by decide,E,loadStore]
    · rw [erase_apply]
      by_cases h : i∈retained
      · simp [h,loadStore,hr]
      · simp only [h,if_false,loadStore,hr]
        by_cases he : i=reverseOut
        · subst i
          simp [E,emptyAt,reverseOut,result]
        · exact (eRead he hr).trans (bZ i h)
  rw [eq] at hF
  have g₁ := bounded_growth (hC.seq hD) reverseOut
  change (D reverseOut).length ≤ _ at g₁
  rw [dO,List.length_reverse,bZ reverseOut (by decide)] at g₁
  simp only [List.length_nil,Nat.zero_add] at g₁
  have H := hA.seq (hB.seq (hC.seq (hD.seq (hE.seq (hF.seq (block_nil_run _))))))
  change Bounded code _ _ (100000*(K+1)^4)
  refine H.weaken ?_
  simp only [retained,List.length_cons,List.length_nil]
  have lK : L ≤ K := by omega
  have ph := Nat.pow_le_pow_left (show L+1 ≤ K+1 by omega) 2
  have pK : (K+1)^2 ≤ (K+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have p₀ : K+1 ≤ (K+1)^4 := by
    calc
      _ = (K+1)^1 := (pow_one _).symm
      _  ≤  _ := Nat.pow_le_pow_right (by omega) (by decide)
  omega

def rowCells (u : ℕ) : ℕ  →  ℕ  →  List Edge
  | 0,_ => []
  | c+1,v => (u,v)::rowCells u c (v+1)

def gridCells : ℕ  →  ℕ  →  List Edge
  | 0,_ => []
  | c+1,u => rowCells u c (u+1)++gridCells c (u+1)

lemma row_cells_range (u v c : ℕ) :
    rowCells u c v=(List.range' v c).map (fun i => (u,i)) := by
  induction c generalizing v with
  | zero => rfl
  | succ c ih => simp [rowCells,ih,List.range'_succ]

lemma grid_cells_pairs (c u : ℕ) : gridCells c u=(pairList c).map (fun uv => (uv.1+u,uv.2+u)) := by
  induction c generalizing u with
  | zero => rfl
  | succ c ih =>
    simp only [gridCells,pairList,ih,row_cells_range,List.range'_eq_map_range,List.map_append,List.map_map]
    apply congrArg₂ List.append
    · apply congrArg (fun f : ℕ  →  Edge => (List.range c).map f)
      funext j
      simp only [Function.comp_apply,zero_add]
      congr 1
      omega
    · apply congrArg (fun f : Edge  →  Edge => (pairList c).map f)
      funext j
      simp only [Function.comp_apply]
      congr 1 <;> omega

def stepCell (blue : Bool) (a : ℕ) (p : ScanAcc) (uv : Edge) : ScanAcc := p.step blue uv.1 uv.2 a

lemma cols_fold (blue : Bool) (a u c v : ℕ) (p : ScanAcc) :
    cols blue a u c v p=(rowCells u c v).foldl (stepCell blue a) p := by
  induction c generalizing p v with
  | zero => rfl
  | succ c ih => simp only [cols,rowCells,List.foldl_cons,stepCell,ih]

lemma rows_fold (blue : Bool) (a c u : ℕ) (p : ScanAcc) :
    rows blue a c u p=(gridCells c u).foldl (stepCell blue a) p := by
  induction c generalizing p u with
  | zero => rfl
  | succ c ih => simp only [rows,gridCells,List.foldl_append,ih,cols_fold]

def activeCells (g : List Edge) (x : List Bool) : List Edge :=
  (g.zip x).filterMap (fun ub => if ub.2 then some ub.1 else none)

lemma scan_word (blue : Bool) (a : ℕ) (g : List Edge) (x : List Bool) (j : ℕ) (w : List ℕ)
    (h : x.length=g.length) :
    (g.foldl (stepCell blue a) ⟨11*j,x,w⟩).written =
      w++((activeCells g x).zipIdx j).flatMap (fun pg => cellNums blue (11*pg.2) pg.1.1 pg.1.2 a) := by
  induction g generalizing x j w with
  | nil => cases x <;> simp_all [activeCells]
  | cons p g ih =>
    cases x with
    | nil => simp at h
    | cons b x =>
      have h' : x.length=g.length := by simpa only [List.length_cons,Nat.add_right_cancel_iff] using h
      cases b
      · simpa [activeCells,stepCell,ScanAcc.step,oneCell] using ih x j w h'
      · have z : 11*j+11=11*(j+1) := by omega
        simp only [List.foldl_cons,stepCell,ScanAcc.step,List.headD_cons,List.tail_cons,oneCell,
          Bool.true_eq,if_true,show true.toNat=1 by rfl,Nat.mul_one,z]
        rw [ih x (j+1) (w++cellNums blue (11*j) p.1 p.2 a) h']
        simp [activeCells,List.append_assoc]

lemma zip_index_fin {α : Type} (L : List α) :
    L.zipIdx 0=(List.finRange L.length).map (fun j => (L[j.val],j.val)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem_zipIdx]

lemma fan_frame_scan (n : ℕ) (x : List Bool) (blue : Bool) (i : Fin n) (h : x.length=n.choose 2) :
    (rows blue i.val n 0 ⟨0,x,[]⟩).written =
      (nearby (incidence n x) i).flatMap (fun d => (fan (n := n) blue d).map number) := by
  have L : x.length=(pairList n).length := (pairList_len n).symm ▸ h
  rw [rows_fold,grid_cells_pairs]
  simp only [Nat.add_zero,Prod.mk.eta,List.map_id_fun]
  rw [show List.map (fun uv : Edge => uv) (pairList n)=pairList n from List.map_id _]
  rw [show (0:ℕ)=11*0 by rfl,scan_word blue i.val (pairList n) x 0 [] L,List.nil_append]
  change ((activeEdges n x).zipIdx 0).flatMap _=_
  rw [zip_index_fin,List.flatMap_map]
  unfold nearby ambient
  rw [List.filter_flatMap,List.flatMap_assoc]
  apply congrArg (fun f => (List.finRange (activeEdges n x).length).flatMap f)
  funext j
  let E := incidence n x
  have hd : (activeEdges n x)[j.val]=((E j).1.val,(E j).2.val) := by
    simp [E,incidence]
  rw [hd]
  simp only [cellNums,fanNums,chosen,Bool.false_eq_true,if_false,if_true,Function.comp_apply]
  by_cases hU : (E j).1=i <;> by_cases hV : (E j).2=i <;>
    simp [List.filter_cons,chosen,fan,offsets,number,edge,Function.comp_def,← Fin.ext_iff,hU,hV,E]

lemma fin_range_vals (n : ℕ) : (List.finRange n).map Fin.val=List.range' 0 n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem_range']

lemma vertex_words_flat (blue : Bool) (x : List Bool) (n W l a : ℕ) :
    vertexWords blue x n W l a =
      (List.range' a l).flatMap (fun i => vertexWord blue x n (W+4*i) i) := by
  induction l generalizing a with
  | zero => rfl
  | succ l ih => simp [vertexWords,ih,List.range'_succ]

lemma tail_words_flat (blue : Bool) (l j : ℕ) :
    tailWords blue l j=(List.range' j l).flatMap (fun i => tailNums blue (11*i)) := by
  induction l generalizing j with
  | zero => rfl
  | succ l ih => simp [tailWords,ih,List.range'_succ]

lemma order_matches (n : ℕ) (x : List Bool) (blue : Bool) (h : x.length=n.choose 2) :
    orderLists blue n x=(route (incidence n x) blue).map number := by
  have he := active_len h
  unfold orderLists route
  simp only [List.map_append,List.map_flatMap]
  apply congrArg₂ List.append
  · rw [vertex_words_flat,← fin_range_vals,List.flatMap_map]
    apply congrArg (fun f => (List.finRange n).flatMap f)
    funext i
    have hx := fan_frame_scan n x blue i h
    simp [vertexWord,frame,Function.comp_def,List.map_append,List.map_flatMap,number,base,hx,he]
  · rw [tail_words_flat,← he,← fin_range_vals,List.flatMap_map]
    apply congrArg (fun f => (List.finRange (activeEdges n x).length).flatMap f)
    funext j
    simp [tailNums,tail,List.map_map,number,edge,Function.comp_def]

lemma cap_valid (n : ℕ) (x : List Bool) (h : x.length=n.choose 2) : n ≤ cap n x := by
  have aux (n : ℕ) : n ≤ n.choose 2+1 := by
    cases n with
    | zero => decide
    | succ n => rw [Nat.choose_succ_succ,Nat.choose_one_right]; omega
  have hN := aux n
  simp only [cap,inputWord,List.length_append]
  omega

lemma reduction_orders (n : ℕ) (x : List Bool) (h : x.length=n.choose 2) :
    reduction (n,x)=orders n x := by
  simp only [reduction,min_eq_right (cap_valid n x h),orders]
  rw [order_matches n x false h,order_matches n x true h]

lemma time_bound : PEqualNP.Library.ComputableInPolyTime
    (fun a : ℕ×List Bool => inputWord a.1 a.2) encodeOrders reduction := by
  let p : Polynomial ℕ := Polynomial.C 100000*(Polynomial.C 15*(Polynomial.X+1)+1)^4
  refine ⟨pack code input result _ _ reduction p ?_⟩
  rintro ⟨n,x⟩
  have h := whole_run n x
  simpa [p,cap,Bounded] using h

end Reduction

end StackCode

end PEqualNP.Outside.L_lib_3379_aux

theorem PEqualNP.Outside.L_lib_3379 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let bitenc := fun p : Nat × List Bool => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ p.2
  let orderenc := PEqualNP.CircuitLowerBounds.encodeList PEqualNP.CircuitLowerBounds.encodeNat
  let outenc := fun p : List Nat × List Nat => orderenc p.1 ++ orderenc p.2
  let old := fun (n : Nat) (x : List Bool) => ∃ c : Fin n  →  Fin 3,
  ∀ u v : Fin n, u < v  → 
    x.getD (u.val*(2*n-u.val-1)/2 + (v.val-u.val-1)) false = true  →  c u  ≠  c v
  let valid := fun (N : Nat) (l : List Nat) => l.Perm (List.range N)
  let proper := fun (c : Nat  →  Fin 3) (l : List Nat) (cyclic : Bool) =>
  (∀ i : Nat, i+1 < l.length  →  c (l.getD i 0)  ≠  c (l.getD (i+1) 0)) ∧
  (cyclic = true  →  c (l.getD (l.length-1) 0)  ≠  c (l.getD 0 0))
  ∃ reduce : Nat × List Bool  →  List Nat × List Nat,
  PEqualNP.Library.ComputableInPolyTime bitenc outenc reduce ∧
  ∀ (n : Nat) (x : List Bool), 0 < n  →  x.length = Nat.choose n 2  → 
    let orders := reduce (n,x)
    let N := 11*(x.count true) + 4*n
    valid N orders.1 ∧ valid N orders.2 ∧
    ∀ cyclic : Bool, old n x ↔ ∃ c, proper c orders.1 cyclic ∧ proper c orders.2 cyclic := by
  refine ⟨PEqualNP.Outside.L_lib_3379_aux.StackCode.Reduction.reduction,
    PEqualNP.Outside.L_lib_3379_aux.StackCode.Reduction.time_bound,?_⟩
  intro n x hn hx
  rw [PEqualNP.Outside.L_lib_3379_aux.StackCode.Reduction.reduction_orders n x hx]
  have hCount :
      @List.count Bool (@instBEqOfDecidableEq Bool (fun a b => Classical.propDecidable (a=b))) true x =
        @List.count Bool (@instBEqOfDecidableEq Bool instDecidableEqBool) true x :=
    congrArg (fun d : DecidableEq Bool => @List.count Bool (@instBEqOfDecidableEq Bool d) true x)
      (Subsingleton.elim _ _)
  simpa only [hCount,PEqualNP.Outside.L_lib_3379_aux.old,PEqualNP.Outside.L_lib_3379_aux.proper] using
    PEqualNP.Outside.L_lib_3379_aux.pure_reduction n x hn hx
