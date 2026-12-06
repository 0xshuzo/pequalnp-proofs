import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2099_aux

open Finset
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open scoped Classical

abbrev Word (n : ℕ) := Fin n→Bool

noncomputable def span {n : ℕ} (f : Word n→Bool) : Finset (Fin n) := by
  exact @Finset.filter (Fin n) (fun i => ∃ x : Word n, f x≠f (Function.update x i (!(x i))))
    (fun _ => Classical.propDecidable _) univ

theorem span_mem {n : ℕ} (f : Word n→Bool) (i : Fin n) :
    i∈span f ↔ ∃ x : Word n, f x≠f (Function.update x i (!(x i))) := by
  simp [span]

def masked {n : ℕ} (S : Finset (Fin n)) (x : Word n) : Word n :=
  fun i => if i∈S then x i else false

theorem masked_of_mem {n : ℕ} {S : Finset (Fin n)} (x : Word n) {i : Fin n} (h : i∈S) :
    masked S x i = x i := by simp [masked,h]

def Bank {X : Type} (w b : ℕ) (r : X→List Bool) (f g : X→Bool) : Prop :=
  ∃ C : Circuit, FanInTwo C ∧ ReadsBack w C ∧ C.size≤b ∧
    ∃ i j : Fin (w+C.size), ∀ x, (C.wires (r x)).getD i.val false=f x ∧
      (C.wires (r x)).getD j.val false=g x

def raw {n : ℕ} (x : Word n) := List.ofFn x++[false,true]

theorem raw_len {n : ℕ} (x : Word n) : (raw x).length=n+2 := by simp [raw]

def wires (G : List Gate) (x : List Bool) := (Circuit.wires ⟨G,0⟩ x)
def get (G : List Gate) (x : List Bool) (i : ℕ) := (wires G x).getD i false

theorem wires_len (G : List Gate) (x : List Bool) : (wires G x).length=x.length+G.length := by
  induction G generalizing x with
  | nil => simp [wires,Circuit.wires]
  | cons a l ih =>
    change (wires l (x++[_])).length=_
    rw [ih]
    simp only [List.length_append,List.length_singleton,List.length_cons,List.length_nil]
    omega

theorem get_raw (G : List Gate) (x : List Bool) (i : ℕ) (hi : i<x.length) :
    get G x i=x.getD i false := by
  induction G generalizing x with
  | nil => rfl
  | cons a l ih =>
    change get l (x++[_]) i=_
    rw [ih _ (by simp; omega)]
    exact List.getD_append _ _ _ _ hi

theorem get_keep (G H : List Gate) (x : List Bool) (i : ℕ) (hi : i<x.length+G.length) :
    get (G++H) x i=get G x i := by
  have he : wires (G++H) x=wires H (wires G x) := by simp [wires,Circuit.wires,List.foldl_append]
  unfold get
  rw [he]
  exact get_raw _ _ _ (by rwa [wires_len])

theorem get_push (G : List Gate) (a : Gate) (x : List Bool) :
    get (G++[a]) x (x.length+G.length) = a.op.eval (a.inputs.map (get G x)) := by
  have he : wires (G++[a]) x = wires G x++[a.op.eval (a.inputs.map (get G x))] := by
    simp only [wires,Circuit.wires,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rfl
  unfold get at *
  rw [he,← wires_len G x]
  simp

theorem get_gate (C : Circuit) (x : List Bool) (hr : ReadsBack x.length C) (j : Fin C.size) :
    get C.gates x (x.length+j.val) =
      (gateAt C j.val).op.eval ((gateAt C j.val).inputs.map (get C.gates x)) := by
  let P := C.gates.take j.val
  let Q := C.gates.drop (j.val+1)
  let G := gateAt C j.val
  have hlen : P.length=j.val := by
    have hj : j.val≤C.gates.length := j.isLt.le
    simp only [P,List.length_take,Nat.min_eq_left hj]
  have he : (P++[G])++Q=C.gates := by
    simp only [P,Q,G,gateAt,List.getD_eq_getElem _ _ j.isLt,List.take_concat_get' _ _ j.isLt,List.take_append_drop]
  change get C.gates x _ = G.op.eval (G.inputs.map _)
  calc
    _ = get (P++[G]) x (x.length+j.val) := by
      rw [← he]
      exact get_keep _ _ _ _ (by simp [hlen])
    _ = G.op.eval (G.inputs.map (get P x)) := by
      rw [← hlen]
      exact get_push _ _ _
    _ = _ := by
      congr 1
      apply List.map_congr_left
      intro u hu
      have hi : u<x.length+P.length := by rw [hlen]; exact hr _ j.isLt _ hu
      have h' : u<x.length+(P++[G]).length := by simp; omega
      rw [← he,get_keep _ Q _ _ h',get_keep P [G] _ _ hi]

def gate (N : ℕ) (C : Circuit) (w : ℕ) : Gate := gateAt C (w-N)

def feeds (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

theorem feeds_sub (g : Gate) : feeds g ⊆ g.inputs := by
  cases h : g.op <;> simp [feeds,h,List.take_subset]

theorem feeds_len (g : Gate) (h : g.inputs.length≤2) : (feeds g).length≤2 := by
  exact (List.Sublist.length_le (by cases he : g.op <;> simp [feeds,he,List.take_sublist])).trans h

theorem feeds_eval (g : Gate) (w : ℕ→Bool) :
    g.op.eval (g.inputs.map w) = g.op.eval ((feeds g).map w) := by
  rcases g with ⟨op,inp⟩
  cases op <;> try rfl
  cases inp <;> rfl

def Inside (N : ℕ) (C : Circuit) (v : ℕ) := N≤v ∧ v<N+C.size

theorem idx_lt {N v : ℕ} {C : Circuit} (hv : Inside N C v) : v-N<C.size := by unfold Inside at hv; omega

theorem earlier {N : ℕ} {C : Circuit} (h : ReadsBack N C) {v u : ℕ}
    (hv : Inside N C v) (hu : u∈feeds (gate N C v)) : u<v := by
  have he := h (v-N) (idx_lt hv) u (feeds_sub _ hu)
  exact he.trans_le (Nat.add_sub_of_le hv.1 |>.le)

theorem gate_in {N : ℕ} {C : Circuit} {v : ℕ} (h : Inside N C v) : gate N C v ∈ C.gates := by
  unfold gate gateAt
  rw [List.getD_eq_getElem _ _ (idx_lt h)]
  exact List.getElem_mem _

theorem get_internal {N : ℕ} {C : Circuit} (h : ReadsBack N C) (x : List Bool) (hl : x.length=N)
    (v : ℕ) (hv : Inside N C v) :
    get C.gates x v=(gate N C v).op.eval ((feeds (gate N C v)).map (get C.gates x)) := by
  let j : Fin C.size := ⟨v-N,idx_lt hv⟩
  have he : x.length+j.val=v := by rw [hl]; exact Nat.add_sub_of_le hv.1
  have rh : ReadsBack x.length C := by rwa [hl]
  have hG := get_gate C x rh j
  rw [he] at hG
  exact hG.trans (feeds_eval _ _)

inductive Path (R : ℕ→ℕ→Prop) : ℕ→ℕ→Prop
  | nil (u) : Path R u u
  | cons {u v z} : R u v → Path R v z → Path R u z

theorem Path.trans {R : ℕ→ℕ→Prop} {u v z : ℕ} (h : Path R u v) (h' : Path R v z) : Path R u z := by
  induction h with
  | nil _ => exact h'
  | cons hh _ ih => exact .cons hh (ih h')

theorem Path.reverseEnds {R : ℕ→ℕ→Prop} {u v : ℕ} (h : Path R u v) :
    u=v ∨ ∃ a, Path R u a ∧ R a v := by
  induction h with
  | nil _ => exact Or.inl rfl
  | cons ha hb ih =>
    rcases ih with h|⟨a,hab,hc⟩
    · exact Or.inr ⟨_,.nil _,h ▸ ha⟩
    · exact Or.inr ⟨a,.cons ha hab,hc⟩

def EdgeR (N : ℕ) (C : Circuit) (u v : ℕ) : Prop := Inside N C v ∧ u∈feeds (gate N C v)
def cone (N : ℕ) (C : Circuit) (root v : ℕ) := Path (EdgeR N C) v root

theorem cone_le {N : ℕ} {C : Circuit} (h : ReadsBack N C) {u v : ℕ} (hu : cone N C v u) :
    u≤v := by
  induction hu with
  | nil _ => exact le_rfl
  | cons he _ ih => exact (earlier h he.1 he.2).le.trans ih

theorem no_dep {N : ℕ} {C : Circuit} (h : ReadsBack N C) {v : ℕ} (hv : v<N+C.size)
    (x y : List Bool) (hx : x.length=N) (hy : y.length=N)
    (hh : ∀ u<N, cone N C v u → x.getD u false=y.getD u false) :
    get C.gates x v=get C.gates y v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hV : v<N
    · rw [get_raw _ _ _ (by rwa [hx]),get_raw _ _ _ (by rwa [hy])]
      exact hh _ hV (.nil _)
    · have hi : Inside N C v := ⟨by omega,hv⟩
      rw [get_internal h x hx v hi,get_internal h y hy v hi]
      congr 1
      apply List.map_congr_left
      intro u hu
      have ht := earlier h hi hu
      exact ih u ht (ht.trans hv) (fun a ha ho => hh a ha (ho.trans (.cons ⟨hi,hu⟩ (.nil _))))

theorem raw_reads {n : ℕ} (x : Word n) (j : Fin n) :
    (List.ofFn x++[false,true]).getD j.val false=x j := by
  rw [List.getD_append _ _ _ _ (by simpa using j.isLt)]
  simp

theorem irrelevant_raw {n : ℕ} (x y : Word n) (j : ℕ) (hj : n≤j) :
    (List.ofFn x++[false,true]).getD j false=(List.ofFn y++[false,true]).getD j false := by
  rw [List.getD_append_right _ _ _ _ (by simpa using hj),
    List.getD_append_right _ _ _ _ (by simpa using hj)]
  simp

theorem ess_cone {n : ℕ} {f : Word n→Bool} {C : Circuit} (h : ReadsBack (n+2) C)
    (v : Fin (n+2+C.size))
    (he : ∀ x, get C.gates (List.ofFn x++[false,true]) v.val=f x) {i : Fin n} (hi : i∈span f) :
    cone (n+2) C v.val i.val := by
  obtain ⟨x,hx⟩ := (span_mem f i).1 hi
  by_contra hn
  apply hx
  rw [← he,← he]
  apply no_dep h v.isLt _ _ (raw_len _) (raw_len _)
  intro u _ hu
  by_cases hu' : u<n
  · let j : Fin n := ⟨u,hu'⟩
    have hJ : j≠i := fun h => hn (congrArg Fin.val h ▸ hu)
    change (List.ofFn x++[false,true]).getD j.val false =
      (List.ofFn (Function.update x i (!(x i)))++[false,true]).getD j.val false
    rw [raw_reads,raw_reads,Function.update_of_ne hJ]
  · exact irrelevant_raw _ _ u (by omega)

noncomputable def chosen (N : ℕ) (C : Circuit) (P : ℕ→Prop) : Finset (Fin C.size) := by
  classical
  exact univ.filter (fun j => P (N+j.val))

theorem chosen_mem {N : ℕ} {C : Circuit} {P : ℕ→Prop} (j : Fin C.size) :
    j∈chosen N C P ↔ P (N+j.val) := by classical simp [chosen]

def gW {s : ℕ} (N : ℕ) : Fin s ↪ ℕ := ⟨fun j => N+j.val,fun _ _ h => Fin.ext (Nat.add_left_cancel h)⟩

noncomputable def core {N : ℕ} {C : Circuit} (a b : ℕ) : Finset (Fin C.size) :=
  chosen N C (fun w => cone N C a w ∨ cone N C b w)

noncomputable def pins (N : ℕ) (C : Circuit) (a b : ℕ) : List ℕ :=
  (core (N := N) (C := C) a b).toList.flatMap (fun j => feeds (gateAt C j.val)) ++ [a,b]

theorem gate_index {N : ℕ} {C : Circuit} {v : ℕ} (hv : Inside N C v) :
    ∃ j : Fin C.size, N+j.val=v ∧ gateAt C j.val=gate N C v := by
  exact ⟨⟨v-N,idx_lt hv⟩,Nat.add_sub_of_le hv.1,rfl⟩

theorem pins_mem {N : ℕ} {C : Circuit} {a b w : ℕ} :
    w∈pins N C a b ↔ cone N C a w ∨ cone N C b w := by
  classical
  unfold pins
  constructor
  · intro h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨j,hj,h₁⟩ := List.mem_flatMap.mp h
      have h₂ := (chosen_mem (N := N) j).1 (Finset.mem_toList.mp hj)
      have he : EdgeR N C w (N+j.val) :=
        ⟨⟨by omega,by have := j.isLt; omega⟩,by simpa [gate] using h₁⟩
      exact h₂.elim (fun h => Or.inl (.cons he h)) (fun h => Or.inr (.cons he h))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact Or.inl (.nil _)
      · exact Or.inr (.nil _)
  · intro h
    have on (r : ℕ) (hr : cone N C r w) (h : r=a ∨ r=b) :
        w∈(core (N := N) (C := C) a b).toList.flatMap (fun j => feeds (gateAt C j.val)) ++ [a,b] := by
      cases hr with
      | nil => exact List.mem_append.mpr (Or.inr (by simp [h]))
      | cons he hp =>
        obtain ⟨j,hj,heq⟩ := gate_index he.1
        apply List.mem_append.mpr
        left
        refine List.mem_flatMap.mpr ⟨j,Finset.mem_toList.mpr ((chosen_mem j).2 ?_),by rw [heq]; exact he.2⟩
        rcases h with rfl|rfl
        · rw [hj]; exact Or.inl hp
        · rw [hj]; exact Or.inr hp
    exact h.elim (fun h => on a h (Or.inl rfl)) (fun h => on b h (Or.inr rfl))

theorem pins_len {N : ℕ} {C : Circuit} (h : FanInTwo C) (a b : ℕ) :
    (pins N C a b).length ≤ 2*(core (N := N) (C := C) a b).card+2 := by
  let I : Finset (Fin C.size) := core (N := N) (C := C) a b
  have pre (l : List (Fin C.size)) :
      (l.flatMap fun j => feeds (gateAt C j.val)).length ≤ 2*l.length := by
    induction l with
    | nil => simp
    | cons j L ih =>
      have he : gateAt C j.val∈C.gates := by
        rw [gateAt,List.getD_eq_getElem _ _ j.isLt]
        exact List.getElem_mem _
      have hh := feeds_len _ (h _ he).2
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have hl := pre I.toList
  rw [length_toList] at hl
  simp only [pins,List.length_append,List.length_cons,List.length_nil]
  exact Nat.add_le_add_right hl 2

theorem two_in_list {α : Type} (L : List α) (f : α→List ℕ) {u : ℕ} {a b : α}
    (ha : a∈L) (hb : b∈L) (hne : a≠b) (h₁ : u∈f a) (h₂ : u∈f b) :
    2 ≤ (L.flatMap f).count u := by
  induction L with
  | nil => exact (List.not_mem_nil ha).elim
  | cons c L ih =>
    simp only [List.flatMap_cons,List.count_append,List.mem_cons] at *
    rcases ha with e|ha
    · subst c
      have h := List.count_pos_iff.mpr h₁
      have hz := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨b,hb.resolve_left hne.symm,h₂⟩)
      omega
    · rcases hb with e|hb
      · subst c
        have h := List.count_pos_iff.mpr h₂
        have hz := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨a,ha,h₁⟩)
        omega
      · have := ih ha hb
        omega

theorem two_parents {N : ℕ} {C : Circuit} {a b u v w : ℕ} (hv : EdgeR N C u v)
    (hw : EdgeR N C u w) (hvw : v≠w)
    (hV : cone N C a v ∨ cone N C b v) (hW : cone N C a w ∨ cone N C b w) :
    2 ≤ (pins N C a b).count u := by
  obtain ⟨i,hi,hei⟩ := gate_index hv.1
  obtain ⟨j,hj,hej⟩ := gate_index hw.1
  have hI : i∈core (N := N) (C := C) a b := (chosen_mem i).2 (hi.symm ▸ hV)
  have hJ : j∈core (N := N) (C := C) a b := (chosen_mem j).2 (hj.symm ▸ hW)
  have hn : i≠j := fun h => hvw (hi.symm.trans (h ▸ hj))
  have h := two_in_list _ (fun k : Fin C.size => feeds (gateAt C k.val))
    (Finset.mem_toList.mpr hI) (Finset.mem_toList.mpr hJ) hn
      (by rw [hei]; exact hv.2) (by rw [hej]; exact hw.2)
  unfold pins
  rw [List.count_append]
  omega

theorem root_parent {N : ℕ} {C : Circuit} {a b u v : ℕ} (hv : EdgeR N C u v)
    (hR : u=a ∨ u=b) (hV : cone N C a v ∨ cone N C b v) :
    2 ≤ (pins N C a b).count u := by
  obtain ⟨i,hi,he⟩ := gate_index hv.1
  have hI : i∈core (N := N) (C := C) a b := (chosen_mem i).2 (hi.symm ▸ hV)
  have hm : u∈(core (N := N) (C := C) a b).toList.flatMap (fun k => feeds (gateAt C k.val)) :=
    List.mem_flatMap.mpr ⟨i,Finset.mem_toList.mpr hI,by rw [he]; exact hv.2⟩
  have hR : u∈[a,b] := by simpa using hR
  have h₀ := List.count_pos_iff.mpr hm
  have h₁ := List.count_pos_iff.mpr hR
  unfold pins
  rw [List.count_append]
  omega

theorem maximal_repeat {N : ℕ} {C : Circuit} (hR : ReadsBack N C) {a b z h : ℕ}
    (hA : cone N C a h) (hB : cone N C b h) (hZ : cone N C h z)
    (hm : ∀ v, cone N C a v → cone N C b v → cone N C v z → v≤h) :
    2 ≤ (pins N C a b).count h := by
  have join (v : ℕ) (hv : EdgeR N C h v) (h₁ : cone N C a v) (h₂ : cone N C b v) : False :=
    (not_le_of_gt (earlier hR hv.1 hv.2)) (hm v h₁ h₂ (hZ.trans (.cons hv (.nil _))))
  cases hA with
  | nil =>
    cases hB with
    | nil =>
      simp [pins,List.count_append]
    | cons hi hp => exact root_parent hi (Or.inl rfl) (Or.inr hp)
  | cons hi hp =>
    cases hB with
    | nil => exact root_parent hi (Or.inr rfl) (Or.inl hp)
    | cons hj hq =>
      exact two_parents hi hj (fun he => join _ hi hp (he ▸ hq)) (Or.inl hp) (Or.inr hq)

theorem best_common {N : ℕ} {C : Circuit} (hR : ReadsBack N C) {a b z : ℕ}
    (hA : cone N C a z) (hB : cone N C b z) :
    ∃ w, cone N C a w ∧ cone N C b w ∧ cone N C w z ∧ 2 ≤ (pins N C a b).count w := by
  classical
  let T := (range (a+1)).filter (fun w => cone N C a w ∧ cone N C b w ∧ cone N C w z)
  have hn : T.Nonempty := ⟨z,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (cone_le hR hA)),hA,hB,.nil _⟩⟩
  let w := T.max' hn
  obtain ⟨_,ha,hb,hz⟩ := mem_filter.mp (max'_mem T hn)
  refine ⟨w,ha,hb,hz,maximal_repeat hR ha hb hz ?_⟩
  intro v va vb vz
  exact le_max' T v (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (cone_le hR va)),va,vb,vz⟩)

def spill (L : List ℕ) (u : ℕ) := L.count u - 1

theorem spill_sum (L : List ℕ) : L.toFinset.card+(∑ u∈L.toFinset,spill L u)=L.length := by
  have hh : (∑ u∈L.toFinset, (1+spill L u)) = L.length := by
    rw [← List.sum_toFinset_count_eq_length L]
    apply sum_congr rfl
    intro u hu
    have hp := List.count_pos_iff.mpr (List.mem_toFinset.mp hu)
    unfold spill
    omega
  simpa [sum_add_distrib] using hh

theorem spill_unique (L : List ℕ) (h : (∑ u∈L.toFinset,spill L u)≤1)
    (a b : ℕ) (ha : 2≤L.count a) (hb : 2≤L.count b) : a=b := by
  by_contra hne
  have hs : ({a,b}:Finset ℕ) ⊆ L.toFinset := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact List.mem_toFinset.mpr (List.count_pos_iff.mp (by omega))
    · have he := mem_singleton.mp hx
      subst x
      exact List.mem_toFinset.mpr (List.count_pos_iff.mp (by omega))
  have hh := Finset.sum_le_sum_of_subset_of_nonneg hs (f := spill L) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hne),sum_singleton] at hh
  have he : spill L a+spill L b ≤ 1 := hh.trans h
  unfold spill at he
  omega

structure Cut {n : ℕ} (C : Circuit) (a b : Fin (n+2+C.size)) (S : Finset (Fin n)) where
  h : ℕ
  hA : cone (n+2) C a.val h
  hB : cone (n+2) C b.val h
  common : ∀ w, (cone (n+2) C a.val w ∧ cone (n+2) C b.val w) ↔ cone (n+2) C h w
  unique : ∀ w, 2 ≤ (pins (n+2) C a.val b.val).count w → w=h
  raw : ∀ w<n+2, (cone (n+2) C a.val w ∨ cone (n+2) C b.val w) ↔
    ∃ i∈S, (i : Fin n).val=w

theorem construct_cut {n : ℕ} {f g : Word n→Bool} (C : Circuit) (hF : FanInTwo C)
    (hR : ReadsBack (n+2) C) (hC : C.size≤(span f∪span g).card-1)
    (a b : Fin (n+2+C.size))
    (hA : ∀ x, get C.gates (List.ofFn x++[false,true]) a.val=f x)
    (hB : ∀ x, get C.gates (List.ofFn x++[false,true]) b.val=g x)
    (hI : (span f∩span g).Nonempty) :
    Nonempty (Cut C a b (span f∪span g)) := by
  classical
  let S := span f∪span g
  let G := core (N := n+2) (C := C) a.val b.val
  let I := pins (n+2) C a.val b.val
  let E := ∑ w∈I.toFinset,spill I w
  have hIS : span f∩span g ⊆ S := inter_subset_left.trans subset_union_left
  have mpos : 0<S.card := card_pos.mpr (hI.mono hIS)
  obtain ⟨i,hi⟩ := hI
  obtain ⟨h,ha,hb,_,hr⟩ := best_common hR (ess_cone hR a hA (mem_inter.mp hi).1)
    (ess_cone hR b hB (mem_inter.mp hi).2)
  have hpart : (S.map Fin.valEmbedding) ∪ (G.map (gW (n+2))) ⊆ I.toFinset := by
    intro w hw
    apply List.mem_toFinset.mpr
    apply pins_mem.mpr
    rcases mem_union.mp hw with hw|hw
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
      rcases mem_union.mp hi with hi|hi
      · exact Or.inl (ess_cone hR a hA hi)
      · exact Or.inr (ess_cone hR b hB hi)
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp hw
      exact (chosen_mem j).1 hj
  have hDis : Disjoint (S.map Fin.valEmbedding) (G.map (gW (n+2))) := by
    rw [Finset.disjoint_left]
    intro w h₁ h₂
    obtain ⟨i,_,rfl⟩ := mem_map.mp h₁
    obtain ⟨j,_,he⟩ := mem_map.mp h₂
    change n+2+j.val=i.val at he
    have := i.isLt
    omega
  have most : S.card+G.card ≤ I.toFinset.card := by
    have h := card_le_card hpart
    rwa [card_union_of_disjoint hDis,card_map,card_map] at h
  have hl : I.length≤2*G.card+2 := pins_len hF _ _
  have he : I.toFinset.card+E=I.length := spill_sum I
  have hEZ : 1≤E := by
    have hp : 2≤I.count h := hr
    have hm : h∈I.toFinset := List.mem_toFinset.mpr (List.count_pos_iff.mp (by omega))
    have hh : spill I h≤E := single_le_sum (f := spill I) (fun _ _ => Nat.zero_le _) hm
    unfold spill at hh
    omega
  have gB : G.card≤S.card-1 := by
    have h := card_le_univ G
    rw [Fintype.card_fin] at h
    exact h.trans hC
  have Gfull : (S.map Fin.valEmbedding) ∪ (G.map (gW (n+2))) = I.toFinset := by
    apply eq_of_subset_of_card_le hpart
    rw [card_union_of_disjoint hDis,card_map,card_map]
    omega
  have hu (w : ℕ) (hw : 2 ≤ I.count w) : w=h := spill_unique I (by omega) w h hw hr
  refine ⟨⟨h,ha,hb,?_,hu,?_⟩⟩
  · intro w
    constructor
    · rintro ⟨h₁,h₂⟩
      obtain ⟨u,_,_,hwu,he⟩ := best_common hR h₁ h₂
      exact hu u he ▸ hwu
    · intro hw
      exact ⟨hw.trans ha,hw.trans hb⟩
  · intro w hw
    rw [← pins_mem,← List.mem_toFinset,← Gfull]
    constructor
    · intro hm
      rcases mem_union.mp hm with hm | hm
      · exact mem_map.mp hm
      · obtain ⟨j,_,he⟩ := mem_map.mp hm
        change n+2+j.val=w at he
        omega
    · intro hm
      exact mem_union_left _ (mem_map.mpr hm)

theorem both_closed {n : ℕ} {C : Circuit} {a b : Fin (n+2+C.size)} {S : Finset (Fin n)}
    (K : Cut C a b S) {u w : ℕ} (hu : cone (n+2) C K.h u) (hne : u≠K.h)
    (hew : EdgeR (n+2) C u w) (hw : cone (n+2) C a.val w ∨ cone (n+2) C b.val w) :
    cone (n+2) C K.h w := by
  cases hu with
  | nil => exact (hne rfl).elim
  | cons e1 e2 =>
    by_contra h
    have h' : _ ≠ w := fun hh => h (hh ▸ e2)
    exact hne (K.unique _ (two_parents e1 hew h'
      (Or.inl (e2.trans K.hA)) hw))

def region (N : ℕ) (C : Circuit) (h r v : ℕ) :=
    cone N C r v ∧ ¬ cone N C h v

theorem roots_or_cut {n : ℕ} {C : Circuit} (hR : ReadsBack (n+2) C)
    {a b : Fin (n+2+C.size)} {S : Finset (Fin n)} (K : Cut C a b S) :
    (a.val=K.h ∨ region (n+2) C K.h a.val a.val) ∧
      (b.val=K.h ∨ region (n+2) C K.h b.val b.val) := by
  constructor
  · by_cases he : cone (n+2) C K.h a.val
    · exact Or.inl ((cone_le hR he).antisymm (cone_le hR K.hA))
    · exact Or.inr ⟨.nil _,he⟩
  · by_cases he : cone (n+2) C K.h b.val
    · exact Or.inl ((cone_le hR he).antisymm (cone_le hR K.hB))
    · exact Or.inr ⟨.nil _,he⟩

theorem cut_children {n : ℕ} {C : Circuit} {a b : Fin (n+2+C.size)} {S : Finset (Fin n)}
    (K : Cut C a b S) {r v w : ℕ} (hr : r=a.val ∨ r=b.val)
    (hw : region (n+2) C K.h r w) (hv : EdgeR (n+2) C v w) :
    v=K.h ∨ region (n+2) C K.h r v := by
  by_cases he : v=K.h
  · exact Or.inl he
  · refine Or.inr ⟨.cons hv hw.1,?_⟩
    intro hn
    apply hw.2
    apply both_closed K hn he hv
    rcases hr with rfl|rfl
    · exact Or.inl hw.1
    · exact Or.inr hw.1

theorem cut_agree {n : ℕ} {C : Circuit} (hR : ReadsBack (n+2) C)
    {a b : Fin (n+2+C.size)} {S : Finset (Fin n)} (K : Cut C a b S) {r : ℕ}
    (hr : r=a.val ∨ r=b.val) (x y : List Bool) (hx : x.length=n+2) (hy : y.length=n+2)
    (hH : get C.gates x K.h=get C.gates y K.h)
    (hV : ∀ i<n+2, region (n+2) C K.h r i → x.getD i false=y.getD i false) :
    get C.gates x r=get C.gates y r := by
  have H : ∀ w<n+2+C.size, region (n+2) C K.h r w → get C.gates x w=get C.gates y w := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hwb hw
      by_cases ht : w<n+2
      · rw [get_raw _ _ _ (by rwa [hx]),get_raw _ _ _ (by rwa [hy])]
        exact hV _ ht hw
      · have hw' : Inside (n+2) C w := ⟨by omega,hwb⟩
        rw [get_internal hR _ hx _ hw',get_internal hR _ hy _ hw']
        congr 1
        apply List.map_congr_left
        intro v hv
        have he := earlier hR hw' hv
        rcases cut_children K hr hw ⟨hw',hv⟩ with heq | hV'
        · rw [heq]
          exact hH
        · exact ih _ he (he.trans hwb) hV'
  have ha := roots_or_cut hR K
  rcases hr with rfl|rfl
  · exact ha.1.elim (fun h => h.symm ▸ hH) (H _ a.isLt)
  · exact ha.2.elim (fun h => h.symm ▸ hH) (H _ b.isLt)

noncomputable def rawSet (n : ℕ) (P : ℕ→Prop) : Finset (Fin n) :=
  univ.filter (fun i => P i.val)

theorem rawSet_mem {n : ℕ} {P : ℕ→Prop} (i : Fin n) : i∈rawSet n P ↔ P i.val := by
  classical simp [rawSet]

theorem code_raw {n : ℕ} (x y : Word n) (P : ℕ→Prop)
    (h : ∀ i∈rawSet n P, x i=y i) : ∀ i<n+2, P i → (raw x).getD i false=(raw y).getD i false := by
  intro i hi hw
  by_cases hi' : i<n
  · let j : Fin n := ⟨i,hi'⟩
    change (raw x).getD j.val false=(raw y).getD j.val false
    simp only [raw,raw_reads]
    exact h j ((rawSet_mem j).2 hw)
  · exact irrelevant_raw x y i (by omega)

def patchInput {n : ℕ} (S : Finset (Fin n)) (x y : Word n) : Word n :=
  fun i => if i∈S then x i else y i

theorem bool_two (a b c : Bool) (h : a≠b) : c=a ∨ c=b := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem update_different {n : ℕ} (x : Word n) {i j : Fin n} (h : j≠i) :
    Function.update x i (!(x i)) j = x j := Function.update_of_ne h _ _

theorem patch_upd {n : ℕ} (S : Finset (Fin n)) (x y : Word n) (i : Fin n) (hi : i∈S) :
    patchInput S (Function.update x i (!(x i))) y =
      Function.update (patchInput S x y) i (!(patchInput S x y i)) := by
  funext j
  by_cases hj : j=i
  · subst j
    simp [patchInput,hi]
  · simp [patchInput,Function.update_of_ne hj]

theorem about_raw {n : ℕ} {f g : Word n→Bool} {C : Circuit}
    (hR : ReadsBack (n+2) C) {a b : Fin (n+2+C.size)}
    (K : Cut C a b (span f∪span g))
    (hA : ∀ x, get C.gates (raw x) a.val=f x)
    (hB : ∀ x, get C.gates (raw x) b.val=g x)
    (hI : (span f∩span g).Nonempty) :
    rawSet n (cone (n+2) C K.h) = span f∩span g ∧
    rawSet n (region (n+2) C K.h a.val) = span f\span g ∧
    rawSet n (region (n+2) C K.h b.val) = span g\span f := by
  classical
  let A := rawSet n (cone (n+2) C K.h)
  let L := rawSet n (region (n+2) C K.h a.val)
  let R := rawSet n (region (n+2) C K.h b.val)
  let h (x : Word n) := get C.gates (raw x) K.h
  have hbH : K.h<n+2+C.size := (cone_le hR K.hA).trans_lt a.isLt
  have hsplit (u v : Word n) (hf : ∀ i∈A, u i=v i) : h u=h v :=
    no_dep hR hbH _ _ (raw_len u) (raw_len v) (code_raw u v _ hf)
  have eqA (u v : Word n) (hh : h u=h v) (hf : ∀ i∈L,u i=v i) : f u=f v := by
    rw [← hA,← hA]
    exact cut_agree hR K (Or.inl rfl) _ _ (raw_len u) (raw_len v) hh (code_raw u v _ hf)
  have eqB (u v : Word n) (hh : h u=h v) (hf : ∀ i∈R,u i=v i) : g u=g v := by
    rw [← hB,← hB]
    exact cut_agree hR K (Or.inr rfl) _ _ (raw_len u) (raw_len v) hh (code_raw u v _ hf)
  have cup (i : Fin n) (hi : i∈A) : i∈span f∪span g := by
    have hh := (rawSet_mem i).1 hi
    have hc : i.val<n+2 := by have := i.isLt; omega
    obtain ⟨j,hj,hj'⟩ := (K.raw _ hc).1 (Or.inl (hh.trans K.hA))
    have hh : j=i := Fin.ext hj'
    rwa [hh] at hj
  have hcommon : span f∩span g ⊆ A := by
    intro i hi
    obtain ⟨hf,hg⟩ := mem_inter.mp hi
    exact (rawSet_mem i).2 ((K.common _).1 ⟨ess_cone hR a hA hf,ess_cone hR b hB hg⟩)
  have disL (i : Fin n) (hi : i∈L) : i∉A := fun ha => ((rawSet_mem i).1 hi).2 ((rawSet_mem i).1 ha)
  have disR (i : Fin n) (hi : i∈R) : i∉A := fun ha => ((rawSet_mem i).1 hi).2 ((rawSet_mem i).1 ha)
  have transfer (u : Word n→Bool) (U : Finset (Fin n))
      (hh : ∀ x y, h x=h y → (∀ i∈U,x i=y i) → u x=u y)
      (hd : ∀ i∈U,i∉A) (hbase : ∃ k∈A,k∈span u) (i : Fin n) (hi : i∈A) :
      i∈span u ↔ i∈span h := by
    constructor
    · intro hiu
      obtain ⟨x,hx⟩ := (span_mem _ _).1 hiu
      refine (span_mem _ _).2 ⟨x,?_⟩
      intro hX
      exact hx (hh _ _ hX (fun j hj => (update_different x (j := j)
        (fun he => hd j hj (he.symm ▸ hi))).symm))
    · intro hih
      by_cases hdep : ∃ k∈A, k∈span u
      · obtain ⟨k,hk,hu⟩ := hdep
        obtain ⟨x,neX⟩ := (span_mem _ _).1 hu
        let y := Function.update x k (!(x k))
        have hXY : ∀ j∈U, x j=y j := fun j hj =>
          (update_different x (j := j) (fun he => hd j hj (he.symm ▸ hk))).symm
        have hne : h x≠h y := fun eq => neX (hh _ _ eq hXY)
        obtain ⟨w,neW⟩ := (span_mem _ _).1 hih
        let z := Function.update w i (!(w i))
        let W := patchInput A w x
        let Z := patchInput A z x
        have hp : h W=h w := hsplit _ _ (by intro j hj; simp [W,patchInput,hj])
        have hq : h Z=h z := hsplit _ _ (by intro j hj; simp [Z,patchInput,hj])
        have eqW : ∀ j∈U, W j=x j := by intro j hj; simp [W,patchInput,hd j hj]
        have eqZ : ∀ j∈U, Z j=x j := by intro j hj; simp [Z,patchInput,hd j hj]
        have upd : Z=Function.update W i (!(W i)) := patch_upd A w x i hi
        apply (span_mem _ _).2
        refine ⟨W,?_⟩
        rw [← upd]
        rcases bool_two (h x) (h y) (h w) hne with h₁|h₁
        · have hz : h z=h y := (bool_two (h x) (h y) (h z) hne).resolve_left
            (fun hh => neW (h₁.trans hh.symm))
          rw [hh W x (hp.trans h₁) eqW,hh Z y (hq.trans hz) (fun j hj => (eqZ j hj).trans (hXY j hj))]
          exact neX
        · have hz : h z=h x := (bool_two (h x) (h y) (h z) hne).resolve_right
            (fun hh => neW (h₁.trans hh.symm))
          rw [hh W y (hp.trans h₁) (fun j hj => (eqW j hj).trans (hXY j hj)),hh Z x (hq.trans hz) eqZ]
          exact Ne.symm neX
      · exfalso
        exact hdep hbase
  obtain ⟨i,hi⟩ := hI
  have hL := transfer f L eqA disL ⟨i,hcommon hi,(mem_inter.mp hi).1⟩
  have hR' := transfer g R eqB disR ⟨i,hcommon hi,(mem_inter.mp hi).2⟩
  have eqCommon : A = span f∩span g := by
    apply le_antisymm _ hcommon
    intro j hj
    have hJ : j∈span h := (mem_union.mp (cup j hj)).elim ((hL j hj).1) ((hR' j hj).1)
    exact mem_inter.mpr ⟨(hL j hj).2 hJ,(hR' j hj).2 hJ⟩
  have pr (r other : Fin (n+2+C.size)) (u v : Word n→Bool)
      (hr : ∀ x, get C.gates (raw x) r.val=u x)
      (ho : ∀ x, get C.gates (raw x) other.val=v x)
      (hBoth : ∀ w, cone (n+2) C r.val w ∧ cone (n+2) C other.val w ↔ cone (n+2) C K.h w)
      (hU : span u∪span v=span f∪span g) (hI : span u∩span v=span f∩span g)
      (hro : r=a ∨ r=b) :
      rawSet n (region (n+2) C K.h r.val)=span u\span v := by
    ext j
    rw [rawSet_mem,mem_sdiff]
    constructor
    · intro hP
      have hv : j∉span v := fun h => hP.2 ((hBoth _).1 ⟨hP.1,ess_cone hR other ho h⟩)
      have hac : j.val<n+2 := by have := j.isLt; omega
      have hW : cone (n+2) C a.val j.val ∨ cone (n+2) C b.val j.val := by
        rcases hro with rfl|rfl
        · exact Or.inl hP.1
        · exact Or.inr hP.1
      obtain ⟨k,hk,hkj⟩ := (K.raw _ hac).1 hW
      have he : k=j := Fin.ext hkj
      rw [← hU,he] at hk
      exact ⟨(mem_union.mp hk).resolve_right hv,hv⟩
    · rintro ⟨hu,hv⟩
      refine ⟨ess_cone hR r hr hu,?_⟩
      intro hh
      have ha : j∈A := (rawSet_mem j).2 hh
      change j∈rawSet n (cone (n+2) C K.h) at ha
      rw [show rawSet n (cone (n+2) C K.h)=A from rfl,eqCommon,← hI] at ha
      exact hv (mem_inter.mp ha).2
  exact ⟨eqCommon,pr a b f g hA hB K.common rfl rfl (Or.inl rfl),pr b a g f hB hA
    (fun w => and_comm.trans (K.common w)) (union_comm _ _) (inter_comm _ _) (Or.inr rfl)⟩

def present {N : ℕ} {C : Circuit} (I : Finset (Fin C.size)) (w : ℕ) : Prop :=
  ∃ i∈I, N+i.val=w

theorem present_chosen {N : ℕ} {C : Circuit} (P : ℕ→Prop) (w : ℕ) :
    present (N := N) (chosen N C P) w ↔ Inside N C w ∧ P w := by
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨⟨by omega,by have := j.isLt; omega⟩,(chosen_mem j).1 hj⟩
  · rintro ⟨hw,hP⟩
    obtain ⟨j,hj,_⟩ := gate_index hw
    exact ⟨j,(chosen_mem j).2 (hj.symm ▸ hP),hj⟩

structure Repack (C D : Circuit) (N M : ℕ) (I : Finset (Fin C.size)) (ext : ℕ→Prop) (f : ℕ→ℕ) where
  prog : Circuit
  move : ℕ→ℕ
  safe : FanInTwo prog ∧ ReadsBack M prog
  prefixOf : D.gates <+: prog.gates
  size_eq : prog.size = D.size+I.card
  live : ∀ w, ext w ∨ present (N := N) I w → move w < M+prog.size
  eval : ∀ x y : List Bool, x.length=N → y.length=M →
    (∀ w, ext w → get D.gates y (f w) = get C.gates x w) →
    ∀ w, ext w ∨ present (N := N) I w → get prog.gates y (move w) = get C.gates x w

theorem transplant (C D : Circuit) {N M : ℕ} (I : Finset (Fin C.size)) (ext : ℕ→Prop) (f : ℕ→ℕ)
    (hc : FanInTwo C ∧ ReadsBack N C) (hd : FanInTwo D ∧ ReadsBack M D)
    (hE : ∀ w, ext w → f w < M+D.size)
    (he : ∀ w, ext w → ¬present (N := N) I w)
    (hP : ∀ j∈I, ∀ w∈feeds (gateAt C j.val), ext w ∨ present (N := N) I w) :
    Nonempty (Repack C D N M I ext f) := by
  classical
  let e := Finset.orderIsoOfFin I rfl
  let U := M+D.size
  let k (w : ℕ) : ℕ := if h : ∃ a : ↥I, N+a.val.val=w then U+(e.symm h.choose).val else f w
  have on (j : ↥I) : k (N+j.val.val) = U+(e.symm j).val := by
    have h : ∃ a : ↥I,N+a.val.val=N+j.val.val := ⟨j,rfl⟩
    have he : h.choose=j := Subtype.ext (Fin.ext (Nat.add_left_cancel h.choose_spec))
    simp only [k,dif_pos h,he]
  have off (w : ℕ) (hw : ext w) : k w = f w := by
    have h : ¬∃ a : ↥I,N+a.val.val=w := by
      rintro ⟨j,hj⟩
      exact he w hw ⟨j.val,j.property,hj⟩
    simp only [k,dif_neg h]
  let newG (j : Fin I.card) : Gate :=
    ⟨(gateAt C (e j).val.val).op,(feeds (gateAt C (e j).val.val)).map k⟩
  let D' : Circuit := ⟨D.gates++List.ofFn newG,0⟩
  have hsize : D'.size=D.size+I.card := by
    have hLen : (List.ofFn newG).length=I.card := List.length_ofFn
    change (D.gates++List.ofFn newG).length=D.gates.length+I.card
    rw [List.length_append,hLen]
  have at_new (j : Fin I.card) : gateAt D' (D.size+j.val)=newG j := by
    have hD : D.gates.length≤D.size+j.val := by change D.size≤D.size+_; omega
    change (D.gates++List.ofFn newG).getD (D.size+j.val) ⟨.or,[]⟩ = _
    rw [List.getD_append_right _ _ _ _ hD]
    have he' : D.size+j.val-D.gates.length=j.val := Nat.add_sub_cancel_left _ _
    rw [he',List.getD_eq_getElem _ _ (by simpa using j.isLt),List.getElem_ofFn]
  have hdF : FanInTwo D' := by
    intro g hg
    rcases List.mem_append.mp hg with h|h
    · exact hd.1 _ h
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
      have hm : gateAt C (e j).val.val∈C.gates := by
        unfold gateAt
        rw [List.getD_eq_getElem _ _ (e j).val.isLt]
        exact List.getElem_mem _
      have hh := hc.1 _ hm
      exact ⟨hh.1,by simp only [newG,List.length_map]; exact feeds_len _ hh.2⟩
  have order (j : Fin I.card) {w : ℕ} (hw : w∈feeds (gateAt C (e j).val.val)) : k w<U+j.val := by
    have h := hP (e j).val (e j).property w hw
    rcases h with hx|hx
    · rw [off w hx]
      exact (hE _ hx).trans_le (Nat.le_add_right _ _)
    · obtain ⟨i,hi,rfl⟩ := hx
      have earlier := hc.2 _ (e j).val.isLt _ (feeds_sub _ hw)
      have hS : (⟨i,hi⟩ : ↥I) < e j := by
        change i.val < (e j).val.val
        omega
      have ht : e.symm (⟨i,hi⟩ : ↥I) < j := by simpa only [e.symm_apply_apply] using e.symm.strictMono hS
      rw [show k (N+i.val)=U+(e.symm (⟨i,hi⟩ : ↥I)).val from on ⟨i,hi⟩]
      exact Nat.add_lt_add_left ht _
  have hdR : ReadsBack M D' := by
    intro j hj w hw
    by_cases hj' : j<D.size
    · change w∈((D.gates++List.ofFn newG).getD j ⟨.or,[]⟩).inputs at hw
      rw [List.getD_append _ _ _ _ hj'] at hw
      exact hd.2 _ hj' _ hw
    · let idx : Fin I.card := ⟨j-D.size,by change j<D'.size at hj; rw [hsize] at hj; omega⟩
      have he : j=D.size+idx.val := by change j=D.size+(j-D.size); omega
      rw [he,at_new] at hw
      have hw' : w∈(feeds (gateAt C (e idx).val.val)).map k := hw
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw'
      have hO := order idx ha
      rw [he]
      unfold U at hO
      omega
  refine ⟨⟨D',k,⟨hdF,hdR⟩,⟨_,rfl⟩,hsize,?_,?_⟩⟩
  · intro w hw
    rw [hsize]
    rcases hw with h | ⟨j,hj,rfl⟩
    · rw [off w h]
      exact (hE _ h).trans_le (by omega)
    · have h := on (⟨j,hj⟩ : ↥I)
      change k (N+j.val)=_ at h
      rw [h]
      have he := (e.symm ⟨j,hj⟩).isLt
      unfold U
      omega
  · intro x y hx hy hIn w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      rintro (hw|hw)
      · rw [off w hw]
        exact (get_keep D.gates (List.ofFn newG) y _ (by rw [hy]; exact hE _ hw)).trans (hIn _ hw)
      · obtain ⟨j,hj,heq⟩ := hw
        let idx := e.symm (⟨j,hj⟩ : ↥I)
        have hidx : (e idx).val=j := congrArg Subtype.val (e.apply_symm_apply _)
        have je : D.size+idx.val<D'.size := by rw [hsize]; have := idx.isLt; omega
        have heK : k w = U+idx.val := by rw [← heq]; exact on ⟨j,hj⟩
        have wB : Inside N C w := ⟨by omega,by have := j.isLt; omega⟩
        have hW : gate N C w=gateAt C j.val := by
          unfold gate
          rw [← heq,Nat.add_sub_cancel_left]
        have rr : ReadsBack y.length D' := by rwa [hy]
        have heval := get_gate D' y rr (⟨D.size+idx.val,je⟩ : Fin D'.size)
        simp only [hy,at_new,newG,hidx,List.map_map] at heval
        rw [heK,show U+idx.val = M+(D.size+idx.val) by unfold U; omega,heval,
          get_internal hc.2 _ hx _ wB,hW]
        congr 1
        apply List.map_congr_left
        intro i hi
        have hR := hc.2 j.val j.isLt i (feeds_sub _ hi)
        exact ih i (hR.trans_eq heq) (hP j hj _ hi)

noncomputable def localPins (C : Circuit) (I : Finset (Fin C.size)) (r : ℕ) : List ℕ :=
  I.toList.flatMap (fun j => feeds (gateAt C j.val)) ++ [r]

theorem local_mem {N : ℕ} {C : Circuit} {P : ℕ→Prop} {r w : ℕ}
    (h : w=r ∨ ∃ v, EdgeR N C w v ∧ P v) :
    w∈localPins C (chosen N C P) r := by
  rcases h with rfl|⟨v,hv,hp⟩
  · simp [localPins]
  · obtain ⟨j,hj,he⟩ := gate_index hv.1
    unfold localPins
    apply List.mem_append.mpr
    left
    exact List.mem_flatMap.mpr ⟨j,Finset.mem_toList.mpr ((chosen_mem j).2 (hj.symm ▸ hp)),
      by rw [he]; exact hv.2⟩

theorem pin_len_one (C : Circuit) (hc : FanInTwo C) (I : Finset (Fin C.size)) (r : ℕ) :
    (localPins C I r).length≤2*I.card+1 := by
  have hb (l : List (Fin C.size)) :
      (l.flatMap (fun j => feeds (gateAt C j.val))).length≤2*l.length := by
    induction l with
    | nil => simp
    | cons j l ih =>
      have hm : gateAt C j.val∈C.gates := by
        unfold gateAt
        rw [List.getD_eq_getElem _ _ j.isLt]
        exact List.getElem_mem _
      have h := feeds_len _ (hc _ hm).2
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  simpa only [localPins,List.length_append,List.length_singleton,length_toList] using
    Nat.add_le_add_right (hb I.toList) 1

theorem local_count {C : Circuit} {N : ℕ} (hc : FanInTwo C) (I : Finset (Fin C.size))
    (U : Finset ℕ) (r : ℕ) (hd : Disjoint U (I.map (gW N)))
    (hw : U ∪ I.map (gW N) ⊆ (localPins C I r).toFinset) :
    U.card≤I.card+1 := by
  have h := (card_le_card hw).trans ((List.toFinset_card_le _).trans (pin_len_one C hc I r))
  rw [card_union_of_disjoint hd,card_map] at h
  omega

theorem shared_budget {n : ℕ} (C : Circuit) (hc : FanInTwo C) (h : ℕ) :
    (rawSet n (cone (n+2) C h)).card ≤ (chosen (n+2) C (cone (n+2) C h)).card+1 := by
  classical
  let R := cone (n+2) C h
  let I := chosen (n+2) C R
  let U := (rawSet n R).map Fin.valEmbedding
  have hd : Disjoint U (I.map (gW (n+2))) := by
    rw [Finset.disjoint_left]
    intro w hw hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hw
    obtain ⟨j,_,he⟩ := mem_map.mp hv
    change n+2+j.val=i.val at he
    have := i.isLt
    omega
  have hC (w : ℕ) (hw : R w) : w ∈ localPins C I h := by
    apply local_mem
    cases hw with
    | nil => exact Or.inl rfl
    | cons e hp => exact Or.inr ⟨_,e,hp⟩
  have hu : U∪I.map (gW (n+2)) ⊆ (localPins C I h).toFinset := by
    intro w hw
    apply List.mem_toFinset.mpr
    apply hC
    rcases mem_union.mp hw with hw|hw
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
      exact (rawSet_mem i).1 hi
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
      exact (chosen_mem i).1 hi
  have H := local_count hc I U h hd hu
  simpa only [U,card_map] using H

theorem private_budget {n : ℕ} {C : Circuit} (hc : FanInTwo C) (hR : ReadsBack (n+2) C)
    {r h : ℕ} (hh : cone (n+2) C r h) :
    (rawSet n (region (n+2) C h r)).card ≤ (chosen (n+2) C (region (n+2) C h r)).card := by
  classical
  let R := region (n+2) C h r
  let A := rawSet n R
  let I := chosen (n+2) C R
  let U := insert h (A.map Fin.valEmbedding)
  have hd : Disjoint U (I.map (gW (n+2))) := by
    rw [Finset.disjoint_left]
    intro w hw hv
    obtain ⟨j,hj,he⟩ := mem_map.mp hv
    rcases mem_insert.mp hw with hew|hw
    · have hh := ((chosen_mem j).1 hj).2
      apply hh
      rw [show n+2+j.val=w from he,hew]
      exact Path.nil _
    · obtain ⟨i,_,rfl⟩ := mem_map.mp hw
      change n+2+j.val=i.val at he
      have := i.isLt
      omega
  have inR (w : ℕ) (hw : R w) : w∈localPins C I r := by
    apply local_mem
    obtain ⟨hP,hN⟩ := hw
    cases hP with
    | nil => exact Or.inl rfl
    | cons he hp =>
      exact Or.inr ⟨_,he,hp,fun h => hN (.cons he h)⟩
  have hit : h∈localPins C I r := by
    apply local_mem
    cases hh with
    | nil => exact Or.inl rfl
    | cons he hp =>
      exact Or.inr ⟨_,he,hp,fun hP => (not_le_of_gt (earlier hR he.1 he.2)) (cone_le hR hP)⟩
  have foo : U∪I.map (gW (n+2)) ⊆ (localPins C I r).toFinset := by
    intro w hw
    apply List.mem_toFinset.mpr
    rcases mem_union.mp hw with hW|hW
    · rcases mem_insert.mp hW with rfl|hW
      · exact hit
      · obtain ⟨i,hi,rfl⟩ := mem_map.mp hW
        exact inR _ ((rawSet_mem i).1 hi)
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp hW
      exact inR _ ((chosen_mem i).1 hi)
  have hn : h∉A.map Fin.valEmbedding := by
    intro hR
    obtain ⟨i,hi,he⟩ := mem_map.mp hR
    have hh := ((rawSet_mem i).1 hi).2
    exact hh (he.symm ▸ Path.nil _)
  have H := local_count hc I U r hd foo
  change (insert h (A.map Fin.valEmbedding)).card ≤ I.card+1 at H
  rw [card_insert_of_notMem hn,card_map] at H
  change A.card ≤ I.card
  omega

theorem support_card {n : ℕ} (S T : Finset (Fin n)) :
    (S∩T).card+(S\T).card+(T\S).card=(S∪T).card := by
  classical
  have hl : S\T = S\(S∩T) := by ext; simp only [mem_sdiff,mem_inter]; tauto
  have hr : T\S = T\(S∩T) := by ext; simp only [mem_sdiff,mem_inter]; tauto
  have hL := card_sdiff_add_card_eq_card (show S∩T⊆S from inter_subset_left)
  have hR := card_sdiff_add_card_eq_card (show S∩T⊆T from inter_subset_right)
  rw [← hl] at hL
  rw [← hr] at hR
  have h := card_union_add_card_inter S T
  omega

theorem all_budgets {n : ℕ} {C : Circuit} (hc : FanInTwo C) (hR : ReadsBack (n+2) C)
    {a b : Fin (n+2+C.size)} {f g : Word n→Bool} (hC : C.size≤(span f∪span g).card-1)
    (K : Cut C a b (span f∪span g)) (hI : (span f∩span g).Nonempty)
    (hf : ∀ x, get C.gates (raw x) a.val=f x) (hg : ∀ x, get C.gates (raw x) b.val=g x) :
    (chosen (n+2) C (cone (n+2) C K.h)).card ≤ (span f∩span g).card-1 ∧
    (chosen (n+2) C (region (n+2) C K.h a.val)).card ≤ (span f\span g).card ∧
    (chosen (n+2) C (region (n+2) C K.h b.val)).card ≤ (span g\span f).card := by
  classical
  let I := chosen (n+2) C (cone (n+2) C K.h)
  let L := chosen (n+2) C (region (n+2) C K.h a.val)
  let R := chosen (n+2) C (region (n+2) C K.h b.val)
  have d₁ : Disjoint I L := by
    rw [Finset.disjoint_left]
    exact fun _ hi hj => ((chosen_mem _).1 hj).2 ((chosen_mem _).1 hi)
  have d₂ : Disjoint (I∪L) R := by
    rw [Finset.disjoint_left]
    intro j hj hr
    rcases mem_union.mp hj with hj|hj
    · exact ((chosen_mem j).1 hr).2 ((chosen_mem j).1 hj)
    · exact ((chosen_mem j).1 hr).2 ((K.common _).1 ⟨((chosen_mem j).1 hj).1,((chosen_mem j).1 hr).1⟩)
  have hL := card_le_univ ((I∪L)∪R)
  rw [card_union_of_disjoint d₂,card_union_of_disjoint d₁,Fintype.card_fin] at hL
  obtain ⟨ha,hb,hd⟩ := about_raw hR K hf hg hI
  have H₀ := shared_budget (n := n) C hc K.h
  have H₁ := private_budget hc hR K.hA
  have H₂ := private_budget hc hR K.hB
  rw [ha] at H₀; rw [hb] at H₁; rw [hd] at H₂
  have H := support_card (span f) (span g)
  have full := card_pos.mpr hI
  change I.card≤_ ∧ L.card≤_ ∧ R.card≤_
  change (span f∩span g).card≤I.card+1 at H₀
  change (span f\span g).card≤L.card at H₁
  change (span g\span f).card≤R.card at H₂
  exact ⟨by omega,by omega,by omega⟩

def null : Circuit := ⟨[],0⟩
theorem null_safe (M : ℕ) : FanInTwo null ∧ ReadsBack M null := by simp [null,FanInTwo,ReadsBack]

def tagged {n : ℕ} (S : Finset (Fin n)) (h : Word n→Bool) (x : Word n) : List Bool :=
  List.ofFn (masked S x)++[h x,false,true]

theorem tagged_len {n : ℕ} (S : Finset (Fin n)) (h : Word n→Bool) (x : Word n) :
    (tagged S h x).length=n+3 := by simp [tagged]

theorem tagged_bit {n : ℕ} (S : Finset (Fin n)) (h : Word n→Bool) (x : Word n) (i : Fin n) :
    (tagged S h x).getD i.val false=masked S x i := by
  unfold tagged
  rw [List.getD_append _ _ _ _ (by simpa using i.isLt)]
  simp

theorem tagged_tail {n : ℕ} (S : Finset (Fin n)) (h : Word n→Bool) (x : Word n) (i : ℕ) :
    (tagged S h x).getD (n+i) false=[h x,false,true].getD i false := by
  unfold tagged
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem raw_tail {n : ℕ} (x : Word n) (i : ℕ) :
    (raw x).getD (n+i) false=[false,true].getD i false := by
  unfold raw
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem h_component {n : ℕ} (C : Circuit) (hc : FanInTwo C ∧ ReadsBack (n+2) C)
    (r : ℕ) (hr : r<n+2+C.size) (A : Finset (Fin n))
    (hA : rawSet n (cone (n+2) C r)=A) (s : ℕ)
    (hs : (chosen (n+2) C (cone (n+2) C r)).card ≤ s) :
    Bank (n+2) s (fun x => raw (masked A x)) (fun x => get C.gates (raw x) r)
      (fun x => get C.gates (raw x) r) := by
  let ext (w : ℕ) := w<n+2 ∧ cone (n+2) C r w
  let I := chosen (n+2) C (cone (n+2) C r)
  have hExt (w : ℕ) (he : ext w) : ¬present (N := n+2) I w := by
    intro hp
    have hI := ((present_chosen _ _).1 hp).1.1
    exact (not_le_of_gt he.1) hI
  have hP (j : Fin C.size) (hj : j∈I) (w : ℕ) (hw : w∈feeds (gateAt C j.val)) :
      ext w ∨ present (N := n+2) I w := by
    have hw' : EdgeR (n+2) C w (n+2+j.val) :=
      ⟨⟨by omega,by have := j.isLt; omega⟩,by simpa [gate] using hw⟩
    have hW : cone (n+2) C r w := .cons hw' ((chosen_mem j).1 hj)
    by_cases h : w<n+2
    · exact Or.inl ⟨h,hW⟩
    · exact Or.inr ((present_chosen _ _).2 ⟨⟨by omega,(earlier hc.2 hw'.1 hw'.2).trans hw'.1.2⟩,hW⟩)
  obtain ⟨P⟩ := transplant C null I ext id hc (null_safe (n+2))
    (fun _ h => h.1) hExt hP
  have root : ext r ∨ present (N := n+2) I r := by
    by_cases h : r<n+2
    · exact Or.inl ⟨h,.nil _⟩
    · exact Or.inr ((present_chosen _ _).2 ⟨⟨by omega,hr⟩,.nil _⟩)
  have HE (x : Word n) : get P.prog.gates (raw (masked A x)) (P.move r)=get C.gates (raw x) r := by
    apply P.eval (raw x) (raw (masked A x)) (raw_len _) (raw_len _) _ r root
    intro w hw
    rw [get_raw _ _ _ (by rw [raw_len]; exact hw.1),
      get_raw _ _ _ (by rw [raw_len]; exact hw.1)]
    apply code_raw _ _ (cone (n+2) C r) _ _ hw.1 hw.2
    intro j hj
    exact masked_of_mem _ (hA ▸ hj)
  exact ⟨P.prog,P.safe.1,P.safe.2,by rw [P.size_eq]; simpa only [null,Circuit.size,List.length_nil,zero_add] using hs,
    ⟨P.move r,P.live _ root⟩,⟨P.move r,P.live _ root⟩,fun x => ⟨HE x,HE x⟩⟩

theorem side_component {n : ℕ} {C : Circuit} (hc : FanInTwo C ∧ ReadsBack (n+2) C)
    {a b : Fin (n+2+C.size)} {S : Finset (Fin n)} (K : Cut C a b S)
    (r : ℕ) (hr₀ : r=a.val ∨ r=b.val)
    (U : Finset (Fin n)) (hU : rawSet n (region (n+2) C K.h r)=U)
    (s : ℕ) (hs : (chosen (n+2) C (region (n+2) C K.h r)).card ≤ s) :
    Bank (n+3) s (tagged U (fun x => get C.gates (raw x) K.h))
      (fun x => get C.gates (raw x) r) (fun x => get C.gates (raw x) r) := by
  let R := region (n+2) C K.h r
  let I := chosen (n+2) C R
  let ext (w : ℕ) := w=K.h ∨ (w<n+2 ∧ R w)
  let adj (w : ℕ) := if w=K.h then n else w
  have ext_raw (w : ℕ) (hw : w<n+2) (h : R w) : ∃ j∈U,(j : Fin n).val=w := by
    have hh : cone (n+2) C a.val w ∨ cone (n+2) C b.val w := by
      rcases hr₀ with hr|hr
      · exact Or.inl (hr ▸ h.1)
      · exact Or.inr (hr ▸ h.1)
    obtain ⟨j,_,he⟩ := (K.raw w hw).1 hh
    have hj : j∈rawSet n R := (rawSet_mem j).2 (he.symm ▸ h)
    exact ⟨j,hU ▸ hj,he⟩
  have Ext (w : ℕ) (hw : ext w) : adj w<n+3+null.size := by
    rcases hw with h|h
    · simp [adj,h,null,Circuit.size]
    · have hn : w≠K.h := fun he => h.2.2 (he.symm ▸ Path.nil _)
      simp only [adj,ite_eq_right hn]
      exact h.1.trans (by omega)
  have noExt (w : ℕ) (hw : ext w) : ¬present (N := n+2) I w := by
    intro h
    have hp := (present_chosen R w).1 h
    rcases hw with he | he
    · exact hp.2.2 (he.symm ▸ Path.nil _)
    · exact (not_le_of_gt he.1) hp.1.1
  have hP (j : Fin C.size) (hj : j∈I) (v : ℕ) (hv : v∈feeds (gateAt C j.val)) :
      ext v ∨ present (N := n+2) I v := by
    have eh : EdgeR (n+2) C v (n+2+j.val) :=
      ⟨⟨by omega,by have := j.isLt; omega⟩,by simpa [gate] using hv⟩
    rcases cut_children K hr₀ ((chosen_mem j).1 hj) eh with h|h
    · exact Or.inl (Or.inl h)
    · by_cases ht : v<n+2
      · exact Or.inl (Or.inr ⟨ht,h⟩)
      · exact Or.inr ((present_chosen R v).2 ⟨⟨by omega,(earlier hc.2 eh.1 eh.2).trans eh.1.2⟩,h⟩)
  obtain ⟨P⟩ := transplant C null I ext adj hc (null_safe _) Ext noExt hP
  let h (x : Word n) := get C.gates (raw x) K.h
  have root : ext r ∨ present (N := n+2) I r := by
    have hr := roots_or_cut hc.2 K
    have hb : r<n+2+C.size := by rcases hr₀ with rfl|rfl; exact a.isLt; exact b.isLt
    have h' : r=K.h ∨ R r := by rcases hr₀ with rfl|rfl; exact hr.1; exact hr.2
    rcases h' with he|he
    · exact Or.inl (Or.inl he)
    · by_cases ht : r<n+2
      · exact Or.inl (Or.inr ⟨ht,he⟩)
      · exact Or.inr ((present_chosen _ _).2 ⟨⟨by omega,hb⟩,he⟩)
  have HE (x : Word n) : get P.prog.gates (tagged U h x) (P.move r)=get C.gates (raw x) r := by
    apply P.eval (raw x) (tagged U h x) (raw_len _) (tagged_len _ _ _) _ r root
    intro w hw
    rcases hw with he|⟨wR,he⟩
    · subst w
      change get [] (tagged U h x) (adj K.h)=h x
      simp only [adj,ite_true,wires,get,Circuit.wires,List.foldl_nil]
      have he := tagged_tail U h x 0
      simpa using he
    · have hn : w≠K.h := fun hew => he.2 (hew.symm ▸ Path.nil _)
      obtain ⟨i,hi,rfl⟩ := ext_raw w wR he
      simp only [adj,ite_eq_right hn]
      rw [get_raw _ _ _ (by rw [tagged_len]; have := i.isLt; omega),tagged_bit,
        get_raw _ _ _ (by rw [raw_len]; have := i.isLt; omega)]
      exact (masked_of_mem _ hi).trans (raw_reads _ _).symm
  exact ⟨P.prog,P.safe.1,P.safe.2,by rw [P.size_eq]; simpa only [null,Circuit.size,List.length_nil,zero_add] using hs,
    ⟨P.move r,P.live _ root⟩,⟨P.move r,P.live _ root⟩,fun x => ⟨HE x,HE x⟩⟩

theorem split_bank {n : ℕ} {f g : Word n→Bool} (hI : (span f∩ span g).Nonempty)
    (h : Bank (n+2) ((span f∪span g).card-1) raw f g) :
    ∃ h : Word n→Bool,
      Bank (n+2) ((span f∩span g).card-1) (fun x => raw (masked (span f∩span g) x)) h h ∧
      Bank (n+3) (span f\span g).card (tagged (span f\span g) h) f f ∧
      Bank (n+3) (span g\span f).card (tagged (span g\span f) h) g g := by
  obtain ⟨C,hf,hr,hSz,a,b,he⟩ := h
  have hA (x : Word n) : get C.gates (raw x) a.val=f x := (he x).1
  have hB (x : Word n) : get C.gates (raw x) b.val=g x := (he x).2
  obtain ⟨K⟩ := construct_cut C hf hr hSz a b hA hB hI
  obtain ⟨eA,eB,eD⟩ := about_raw hr K hA hB hI
  obtain ⟨hSA,hSB,hSD⟩ := all_budgets hf hr hSz K hI hA hB
  refine ⟨fun x => get C.gates (raw x) K.h,?_ ,?_ ,?_⟩
  · exact h_component C ⟨hf,hr⟩ K.h ((cone_le hr K.hA).trans_lt a.isLt) _ eA _ hSA
  · have h := side_component ⟨hf,hr⟩ K a.val (Or.inl rfl) _ eB _ hSB
    rw [funext hA] at h
    exact h
  · have h := side_component ⟨hf,hr⟩ K b.val (Or.inr rfl) _ eD _ hSD
    rw [funext hB] at h
    exact h

theorem all_live {N : ℕ} {C : Circuit} {w : ℕ} (hw : w<N+C.size) :
    w<N ∨ present (N := N) (univ : Finset (Fin C.size)) w := by
  by_cases h : w<N
  · exact Or.inl h
  · let i : Fin C.size := ⟨w-N,by omega⟩
    exact Or.inr ⟨i,mem_univ _,by change N+(w-N)=w; omega⟩

theorem transplant_all (C D : Circuit) {N M : ℕ} (sw : ℕ→ℕ)
    (hc : FanInTwo C ∧ ReadsBack N C) (hd : FanInTwo D ∧ ReadsBack M D)
    (hr : ∀ w<N, sw w<M+D.size) :
    Nonempty (Repack C D N M (univ : Finset (Fin C.size)) (fun w => w<N) sw) := by
  refine transplant C D _ _ sw hc hd hr ?_ ?_
  · rintro w hw ⟨i,_,he⟩
    omega
  · intro j _ w hw
    exact all_live ((hc.2 _ j.isLt _ (feeds_sub _ hw)).trans (Nat.add_lt_add_left j.isLt _))

theorem prefix_get (x : List Bool) {G H : List Gate} (hh : G <+: H) (i : ℕ)
    (hi : i<x.length+G.length) : get H x i=get G x i := by
  obtain ⟨T,rfl⟩ := hh
  exact get_keep G T x i hi

def wireMask {n : ℕ} (S : Finset (Fin n)) (w : ℕ) :=
  if h : w<n then if (⟨w,h⟩ : Fin n)∈S then w else n else w

def wireTagged {n : ℕ} (S : Finset (Fin n)) (j w : ℕ) :=
  if w<n then wireMask S w else if w=n then j else w-1

theorem mask_bound {n : ℕ} (S : Finset (Fin n)) {w : ℕ} (h : w<n+2) :
    wireMask S w<n+2 := by
  unfold wireMask
  split
  · split <;> omega
  · exact h

theorem mask_value {n : ℕ} (S : Finset (Fin n)) (x : Word n) {w : ℕ} (h : w<n+2) :
    (raw x).getD (wireMask S w) false=(raw (masked S x)).getD w false := by
  by_cases hw : w<n
  · let i : Fin n := ⟨w,hw⟩
    change (raw x).getD (wireMask S i.val) false=(raw (masked S x)).getD i.val false
    rw [show (raw (masked S x)).getD i.val false=masked S x i from raw_reads _ _]
    by_cases hi : i∈S
    · simp only [wireMask,masked,dif_pos i.isLt,ite_eq_left hi]
      exact raw_reads _ _
    · simp only [wireMask,masked,dif_pos i.isLt,ite_eq_right hi]
      have he := raw_tail x 0
      simpa using he
  · rw [wireMask,dif_neg hw]
    exact irrelevant_raw _ _ _ (by omega)

theorem tagged_bound {n : ℕ} (S : Finset (Fin n)) {w j d : ℕ} (hj : j<n+2+d) (h : w<n+3) :
    wireTagged S j w<n+2+d := by
  unfold wireTagged
  by_cases hw : w<n
  · rw [ite_eq_left hw]
    exact (mask_bound S (by omega)).trans_le (by omega)
  · rw [ite_eq_right hw]
    split <;> omega

theorem tagged_agree {n : ℕ} (D : Circuit) (S : Finset (Fin n)) (x : Word n) (j : ℕ) (h : Word n→Bool)
    (hp : get D.gates (raw x) j=h x) {w : ℕ} (hw : w<n+3) :
    get D.gates (raw x) (wireTagged S j w)=(tagged S h x).getD w false := by
  by_cases hW : w<n
  · unfold wireTagged
    rw [ite_eq_left hW,get_raw _ _ _ (by rw [raw_len]; apply mask_bound S; omega)]
    exact (mask_value S x (by omega)).trans
      ((raw_reads (masked S x) ⟨w,hW⟩).trans (tagged_bit S h x ⟨w,hW⟩).symm)
  · unfold wireTagged
    rw [ite_eq_right hW]
    by_cases hh : w=n
    · subst w
      rw [ite_eq_left rfl,hp]
      have he := tagged_tail S h x 0
      simpa using he.symm
    · rw [ite_eq_right hh,get_raw _ _ _ (by rw [raw_len]; omega)]
      have he : w=n+1 ∨ w=n+2 := by omega
      rcases he with he|he
      · rw [he,show n+1-1=n by omega,tagged_tail]
        have h' := raw_tail x 0
        simpa using h'
      · rw [he,show n+2-1=n+1 by omega,tagged_tail,raw_tail]
        rfl

theorem share_bank {n : ℕ} {f g : Word n→Bool} (hI : (span f∩span g).Nonempty)
    (hs : ∃ h : Word n→Bool,
      Bank (n+2) ((span f∩span g).card-1) (fun x => raw (masked (span f∩span g) x)) h h ∧
      Bank (n+3) (span f\span g).card (tagged (span f\span g) h) f f ∧
      Bank (n+3) (span g\span f).card (tagged (span g\span f) h) g g) :
    Bank (n+2) ((span f∪span g).card-1) raw f g := by
  obtain ⟨h,hA,hB,hD⟩ := hs
  obtain ⟨C₁,f₁,r₁,g₁,t₁,_,e₁⟩ := hA
  obtain ⟨C₂,f₂,r₂,g₂,t₂,_,e₂⟩ := hB
  obtain ⟨C₃,f₃,r₃,g₃,t₃,_,e₃⟩ := hD
  let A := span f∩span g
  let B := span f\span g
  let D := span g\span f
  obtain ⟨P⟩ := transplant_all C₁ null (wireMask A) ⟨f₁,r₁⟩ (null_safe (n+2)) (fun w hw => mask_bound A hw)
  let hWire := P.move t₁.val
  have hW : hWire < n+2+P.prog.size := P.live _ (all_live t₁.isLt)
  have hval (x : Word n) : get P.prog.gates (raw x) hWire=h x := by
    have he := P.eval (raw (masked A x)) (raw x) (raw_len _) (raw_len _) (fun w hw => by
      rw [get_raw _ _ _ (by rw [raw_len]; exact mask_bound A hw),get_raw _ _ _ (by rwa [raw_len])]
      exact mask_value A x hw) t₁.val (all_live t₁.isLt)
    exact he.trans (e₁ x).1
  obtain ⟨Q⟩ := transplant_all C₂ P.prog (wireTagged B hWire) ⟨f₂,r₂⟩ P.safe
    (fun w hw => tagged_bound B hW hw)
  let tapF := Q.move t₂.val
  have hFT : tapF<n+2+Q.prog.size := Q.live _ (all_live t₂.isLt)
  have fval (x : Word n) : get Q.prog.gates (raw x) tapF=f x := by
    have he := Q.eval (tagged B h x) (raw x) (tagged_len _ _ _) (raw_len _)
      (fun w hw => (tagged_agree P.prog B x hWire h (hval x) hw).trans
        (get_raw _ _ _ (by rwa [tagged_len])).symm) t₂.val (all_live t₂.isLt)
    exact he.trans (e₂ x).1
  have hWQ : hWire<n+2+Q.prog.size := by rw [Q.size_eq]; omega
  have hvalQ (x : Word n) : get Q.prog.gates (raw x) hWire=h x :=
    (prefix_get _ Q.prefixOf _ (by rw [raw_len]; exact hW)).trans (hval x)
  obtain ⟨R⟩ := transplant_all C₃ Q.prog (wireTagged D hWire) ⟨f₃,r₃⟩ Q.safe
    (fun w hw => tagged_bound D hWQ hw)
  have gval (x : Word n) : get R.prog.gates (raw x) (R.move t₃.val)=g x := by
    have he := R.eval (tagged D h x) (raw x) (tagged_len _ _ _) (raw_len _)
      (fun w hw => (tagged_agree Q.prog D x hWire h (hvalQ x) hw).trans
        (get_raw _ _ _ (by rwa [tagged_len])).symm) t₃.val (all_live t₃.isLt)
    exact he.trans (e₃ x).1
  have hbudget : R.prog.size≤(span f∪span g).card-1 := by
    have size1 : P.prog.size=C₁.size := by
      rw [P.size_eq,card_univ,Fintype.card_fin]
      change 0+C₁.size=C₁.size
      simp
    have size2 : Q.prog.size=C₁.size+C₂.size := by
      rw [Q.size_eq,size1,card_univ,Fintype.card_fin]
    have size3 : R.prog.size=C₁.size+C₂.size+C₃.size := by
      rw [R.size_eq,size2,card_univ,Fintype.card_fin]
    rw [size3]
    have he := support_card (span f) (span g)
    have hp := card_pos.mpr hI
    omega
  exact ⟨R.prog,R.safe.1,R.safe.2,hbudget,⟨tapF,by rw [R.size_eq]; omega⟩,
    ⟨R.move t₃.val,R.live _ (all_live t₃.isLt)⟩,
    fun x => ⟨(prefix_get _ R.prefixOf _ (by rw [raw_len]; exact hFT)).trans (fval x),gval x⟩⟩

theorem solve {n : ℕ} (f g : Word n→Bool) (hI : (span f∩span g).Nonempty) :
    Bank (n+2) ((span f∪span g).card-1) raw f g ↔
      ∃ h : Word n→Bool,
        Bank (n+2) ((span f∩span g).card-1) (fun x => raw (masked (span f∩span g) x)) h h ∧
        Bank (n+3) (span f\span g).card (tagged (span f\span g) h) f f ∧
        Bank (n+3) (span g\span f).card (tagged (span g\span f) h) g g :=
  ⟨split_bank hI,share_bank hI⟩

end PEqualNP.Outside.L_lib_2099_aux

theorem PEqualNP.Outside.L_lib_2099 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n : Nat) (f g : (Fin n → Bool) → Bool),
  let support := fun (u : (Fin n → Bool) → Bool) =>
    (Finset.univ : Finset (Fin n)).filter (fun i =>
      ∃ x : Fin n → Bool, u x ≠ u (Function.update x i (!(x i))))
  let A := support f ∩ support g
  let B := support f \ support g
  let D := support g \ support f
  let bits := fun (S : Finset (Fin n)) (x : Fin n → Bool) =>
    List.ofFn (fun i : Fin n => if i ∈ S then x i else false)
  let bank := fun (w b : Nat) (raw : (Fin n → Bool) → List Bool)
      (u v : (Fin n → Bool) → Bool) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack w C ∧ C.size ≤ b ∧
      ∃ p q : Fin (w+C.size), ∀ x : Fin n → Bool,
        let z := C.wires (raw x)
        z.getD p.val false = u x ∧ z.getD q.val false = v x
  A.Nonempty →
    (bank (n+2) ((support f ∪ support g).card-1) (fun x => List.ofFn x ++ [false,true]) f g ↔
      ∃ h : (Fin n → Bool) → Bool,
        bank (n+2) (A.card-1) (fun x => bits A x ++ [false,true]) h h ∧
        bank (n+3) B.card (fun x => bits B x ++ [h x,false,true]) f f ∧
        bank (n+3) D.card (fun x => bits D x ++ [h x,false,true]) g g) := by
  intro n f g support A B D bits bank hI
  have eqUp (x : Fin n→Bool) (i : Fin n) (D E : DecidableEq (Fin n)) :
      @Function.update (Fin n) (fun _ => Bool) D x i (!(x i)) =
      @Function.update (Fin n) (fun _ => Bool) E x i (!(x i)) := by rw [Subsingleton.elim D E]
  have hS (f : (Fin n→Bool)→Bool) : support f=PEqualNP.Outside.L_lib_2099_aux.span f := by
    ext i
    rw [PEqualNP.Outside.L_lib_2099_aux.span_mem]
    constructor
    · intro hi
      have hf := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hi
      obtain ⟨_,x,h⟩ := hf
      exact ⟨x,fun he => h (he.trans (congrArg f (eqUp x i _ _)))⟩
    · rintro ⟨x,h⟩
      exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
        ⟨Finset.mem_univ _,x,fun he => h (he.trans (congrArg f (eqUp x i _ _)))⟩
  let D0 : DecidableEq (Fin n) := instDecidableEqFin n
  have hUnion (S T : Finset (Fin n)) (D : DecidableEq (Fin n)) :
      @Max.max _ (@Finset.instMax (Fin n) D) S T = @Max.max _ (@Finset.instMax (Fin n) D0) S T := by
    rw [Subsingleton.elim D D0]
  have hInter (S T : Finset (Fin n)) (D : DecidableEq (Fin n)) :
      @Min.min _ (@Finset.instMin (Fin n) D) S T = @Min.min _ (@Finset.instMin (Fin n) D0) S T := by
    rw [Subsingleton.elim D D0]
  have hDiff (S T : Finset (Fin n)) (D : DecidableEq (Fin n)) :
      @SDiff.sdiff _ (@Finset.instSDiff (Fin n) D) S T = @SDiff.sdiff _ (@Finset.instSDiff (Fin n) D0) S T := by
    rw [Subsingleton.elim D D0]
  have hBits (S : Finset (Fin n)) (x : Fin n→Bool) :
      bits S x = List.ofFn (PEqualNP.Outside.L_lib_2099_aux.masked S x) := by
    apply congrArg List.ofFn
    funext i
    by_cases h : i∈S <;> simp [bits,PEqualNP.Outside.L_lib_2099_aux.masked,h]
  have hBank (w b : ℕ) (r : (Fin n→Bool)→List Bool) (f g : (Fin n→Bool)→Bool) :
      bank w b r f g ↔ PEqualNP.Outside.L_lib_2099_aux.Bank w b r f g := Iff.rfl
  have hI' : (PEqualNP.Outside.L_lib_2099_aux.span f ∩ PEqualNP.Outside.L_lib_2099_aux.span g).Nonempty := by
    simpa only [A,hS,hInter] using hI
  simp only [A,B,D,hS,hUnion,hInter,hDiff,hBits,hBank]
  exact PEqualNP.Outside.L_lib_2099_aux.solve f g hI'
