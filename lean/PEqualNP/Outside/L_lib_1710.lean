import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1710_aux

open Finset Function PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)

abbrev F (k : Nat) := Finset (Fin k)
abbrev Code (k n : Nat) := Fin n → Fin k → Bool

def bits {p : Nat} (l : Fin p) := List.ofFn (fun h : Fin p => decide (h=l))
abbrev sig {p : Nat} (D : Circuit) (w : Nat) : F p :=
  univ.filter (fun l => (D.wires (bits l)).getD w false = true)
def wire {p : Nat} (D : Circuit) (w : Nat) (l : Fin p) := (D.wires (bits l)).getD w false
def binary (D : Circuit) := ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length=2
def Decodes {p : Nat} (d : Nat) (S : Finset (F p)) :=
  ∃ D : Circuit, D.size ≤ d ∧ ReadsBack p D ∧ binary D ∧
    ∀ T ∈ S, ∃ w < p+D.size, (sig D w : F p)=T

def run (G : List Gate) (x : List Bool) : List Bool := (Circuit.mk G 0).wires x

theorem len (G : List Gate) (x : List Bool) :
    (run G x).length=x.length+G.length := by
  induction G generalizing x with
  | nil => simp [run,Circuit.wires]
  | cons g G ih =>
    unfold run Circuit.wires
    simp only [List.foldl_cons]
    rw [show G.foldl _ _ = run G _ from rfl, ih]
    simp
    omega

theorem prefix_eq (G H : List Gate) (x : List Bool) (i : Nat)
    (hi : i < x.length+G.length) :
    (run (G++H) x).getD i false = (run G x).getD i false := by
  have step (K : List Gate) (w : List Bool) (k : Nat) (hk : k < w.length) :
      (run K w).getD k false = w.getD k false := by
    induction K generalizing w with
    | nil => rfl
    | cons g K ih =>
      change (run K (w++[_])).getD k false = _
      rw [ih _ (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
  rw [show run (G++H) x = run H (run G x) by simp [run,Circuit.wires,List.foldl_append]]
  apply step
  rwa [len]

theorem input {p : Nat} (D : Circuit) (w : Fin p) :
    (sig D w.val : F p) = {w} := by
  ext l
  have h := prefix_eq [] D.gates (bits l) w.val (by simp [bits,w.isLt])
  change wire D w.val l = (bits l).getD w.val false at h
  simp only [bits,List.getD_eq_getElem?_getD,List.getElem?_ofFn,w.isLt,dif_pos,Option.getD_some] at h
  simp only [sig,mem_filter,mem_univ,true_and,mem_singleton]
  change wire D w.val l = true ↔ _
  rw [h,decide_eq_true_eq,eq_comm]

theorem after {p : Nat} (D : Circuit) (j : Nat) (hj : j < D.gates.length)
    (a b : Nat) (hop : gateAt D j = ⟨GateOp.or,[a,b]⟩)
    (ha : a < p+j) (hb : b < p+j) :
    (sig D (p+j) : F p) = sig D a ∪ sig D b := by
  ext l
  let x := bits l
  let G := D.gates.take j
  let g := D.gates[j]
  let H := D.gates.drop (j+1)
  have lx : x.length=p := by simp [x,bits]
  have lg : G.length=j := by simp [G,Nat.min_eq_left hj.le]
  have hg : g = ⟨GateOp.or,[a,b]⟩ := by
    simpa [g,gateAt,List.getD_eq_getElem?_getD,hj] using hop
  have pre : G++[g] = D.gates.take (j+1) := (List.take_succ_eq_append_getElem hj).symm
  have cuts : D.gates=(G++[g])++H := by rw [pre]; exact (List.take_append_drop ..).symm
  have read (i : Nat) (hi : i < p+j) :
      (run G x).getD i false = (run D.gates x).getD i false := by
    have eq : D.gates=G++([g]++H) := by simpa only [List.append_assoc] using cuts
    rw [eq]
    exact (prefix_eq G ([g]++H) x i (by simpa [lx,lg] using hi)).symm
  have tail : wire D (p+j) l = (run (G++[g]) x).getD (p+j) false := by
    change (run D.gates x).getD (p+j) false = _
    rw [cuts]
    apply prefix_eq
    simp [lx,lg]
  have lw : (run G x).length=p+j := by rw [len,lx,lg]
  have endbit (w : List Bool) (b : Bool) : (w++[b]).getD w.length false = b := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_right]
  simp only [sig,mem_filter,mem_univ,true_and,mem_union]
  change wire D (p+j) l = true ↔ wire D a l = true ∨ wire D b l = true
  rw [tail]
  have eq : run (G++[g]) x = run G x ++
      [((run G x).getD a false || (run G x).getD b false)] := by
    rw [hg]
    simp [run,Circuit.wires,List.foldl_append,GateOp.eval]
  rw [eq,← lw,endbit,read a ha,read b hb]
  change ((run D.gates x).getD a false || (run D.gates x).getD b false) = true ↔
    (run D.gates x).getD a false = true ∨ (run D.gates x).getD b false = true
  simp only [Bool.or_eq_true]

theorem gateForm {D : Circuit} (h : binary D) (j : Nat) (hj : j < D.gates.length) :
    ∃ a b, gateAt D j = ⟨GateOp.or,[a,b]⟩ := by
  have he : gateAt D j = D.gates[j] := by simp [gateAt,List.getD_eq_getElem?_getD,hj]
  have hh := h D.gates[j] (List.getElem_mem hj)
  generalize D.gates[j] = g at he hh
  obtain ⟨o,ks⟩ := g
  obtain ⟨ho,hk⟩ := hh
  change o=GateOp.or at ho
  change ks.length=2 at hk
  subst o
  cases ks with
  | nil => simp at hk
  | cons a ks =>
    cases ks with
    | nil => simp at hk
    | cons b ks =>
      have : ks=[] := List.eq_nil_of_length_eq_zero (by change ks.length+1+1=2 at hk; omega)
      subst ks
      exact ⟨a,b,he⟩

def edit (p : Nat) (D : Circuit) (R : Nat → Option (Nat × Nat)) : Circuit :=
  ⟨List.ofFn (fun j : Fin D.size =>
    (R (p+j.val)).elim (gateAt D j.val) (fun ab => ⟨GateOp.or,[ab.1,ab.2]⟩)),0⟩

theorem edit_size (p : Nat) (D : Circuit) (R : Nat → Option (Nat × Nat)) :
    (edit p D R).size=D.size := by simp [edit,Circuit.size]

theorem edit_gate {p : Nat} (D : Circuit) (R : Nat → Option (Nat × Nat)) (j : Nat)
    (h : j<D.gates.length) :
    gateAt (edit p D R) j =
      (R (p+j)).elim (gateAt D j) (fun ab => ⟨GateOp.or,[ab.1,ab.2]⟩) := by
  simp [edit,gateAt,List.getD_eq_getElem?_getD,Circuit.size,h]

theorem edit_valid {p : Nat} {D : Circuit} (back : ReadsBack p D) (bin : binary D)
    {R : Nat → Option (Nat × Nat)} (hr : ∀ w a b, R w=some (a,b) → a<w ∧ b<w) :
    ReadsBack p (edit p D R) ∧ binary (edit p D R) := by
  have hel : (edit p D R).gates.length=D.gates.length := edit_size p D R
  constructor
  · intro j hj i h
    rw [hel] at hj
    rw [edit_gate _ _ _ hj] at h
    cases e : R (p+j) with
    | none =>
      exact back j hj i (by simpa [e] using h)
    | some ab =>
      obtain ⟨a,b⟩ := ab
      have hab := hr _ _ _ e
      simp [e] at h
      rcases h with rfl|rfl <;> tauto
  · intro g hg
    obtain ⟨j,hj,hg⟩ := List.mem_iff_getElem.mp hg
    have hoj := hj
    rw [hel] at hoj
    have e : gateAt (edit p D R) j = g := by
      simpa [gateAt,List.getD_eq_getElem?_getD,hj] using hg
    rw [← e,edit_gate _ _ _ hoj]
    cases h : R (p+j) with
    | none => obtain ⟨a,b,eq⟩ := gateForm bin j hoj; simp [eq]
    | some ab => simp

theorem preserved {p : Nat} {D : Circuit} (back : ReadsBack p D) (bin : binary D)
    (R : Nat → Option (Nat × Nat)) (w : Nat) (hw : w<p+D.size)
    (hv : ∀ v, (R v).isSome → ¬ (sig D v : F p) ⊆ sig D w) :
    (sig (edit p D R) w : F p) = sig D w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases h : w<p
    · rw [input (p := p) (edit p D R) ⟨w,h⟩, input (p := p) D ⟨w,h⟩]
    · let j := w-p
      have ej : w=p+j := by dsimp [j]; omega
      have hj : j<D.gates.length := by change w<p+D.gates.length at hw; omega
      obtain ⟨a,b,g⟩ := gateForm bin j hj
      have ha := back j hj a (by simp [g])
      have hb := back j hj b (by simp [g])
      have eq : (sig D w : F p) = sig D a ∪ sig D b := by rw [ej]; exact after D j hj a b g ha hb
      have ra : ¬ (R w).isSome → R w=none := by cases R w <;> simp
      have hRa : R w=none := ra (fun h => hv w h (fun _ hx => hx))
      have g' : gateAt (edit p D R) j = ⟨GateOp.or,[a,b]⟩ := by
        rw [edit_gate _ _ _ hj,← ej,hRa]
        exact g
      have hj' : j < (edit p D R).gates.length := by
        change j < (edit p D R).size
        rwa [edit_size]
      rw [ej,after _ j hj' a b g' ha hb,← ej,eq]
      congr 1
      · exact ih a (by omega) (by omega) (fun v hr hs => hv v hr (eq ▸ (Subset.trans hs subset_union_left)))
      · exact ih b (by omega) (by omega) (fun v hr hs => hv v hr (eq ▸ (Subset.trans hs subset_union_right)))

def mask {k : Nat} (j : Option (Fin k)) : F k := univ.filter (fun a => j≠some a)
theorem mem_mask {k : Nat} {a : Fin k} {j : Option (Fin k)} :
    a∈mask j ↔ j≠some a := by simp [mask]

def literal {k n : Nat} (c : Code k n) (i : Fin n) (a : Fin k) : Fin (2*k) :=
  ⟨2*a.val+(if c i a then 1 else 0),by have ha := a.isLt; split <;> omega⟩
def row {k n : Nat} (c : Code k n) (i : Fin n) (R : F k) : F (2*k) :=
  R.image (literal c i)
def Bank {k n : Nat} (c : Code k n) (K : Bool → Fin n → F k) : Finset (F (2*k)) :=
  univ.image (fun b : Bool × Fin n => row c b.2 (K b.1 b.2))
def fl {k n : Nat} (c : Code k n) (i : Fin n) (a h : Fin k) :=
  if h=a then !(c i h) else c i h
def Sep {k n : Nat} (c : Code k n) (K : Bool → Fin n → F k) :=
  ∀ i z, i≠z → ∃ j ∈ K false i, j∈K true z ∧ c i j≠c z j
def Square {k n : Nat} (c : Code k n) :=
  ∀ (i : Fin n) (a b : Fin k), a≠b →
    ∃ z : Fin n, z≠i ∧ ∀ h : Fin k, h≠a → h≠b → c z h=c i h

theorem literal_eq {k n : Nat} {c : Code k n} {i z : Fin n} {a b : Fin k}
    (h : literal c i a=literal c z b) : a=b ∧ c i a=c z b := by
  have he := congrArg Fin.val h
  change 2*a.val+(if c i a then 1 else 0)=2*b.val+(if c z b then 1 else 0) at he
  cases e : c i a <;> cases f : c z b <;> simp [e,f] at he ⊢ <;>
    first | omega | exact Fin.ext (by omega)

theorem row_card {k n : Nat} (c : Code k n) (i : Fin n) (R : F k) :
    (row c i R).card=R.card :=
  card_image_of_injective _ (fun _ _ h => (literal_eq h).1)

theorem row_sub {k n : Nat} {c : Code k n} {i z : Fin n} {R S : F k}
    (h : row c i R ⊆ row c z S) (a : Fin k) (ha : a∈R) : a∈S ∧ c i a=c z a := by
  obtain ⟨b,hb,he⟩ := mem_image.mp (h (mem_image_of_mem _ ha))
  obtain ⟨h,ce⟩ := literal_eq he
  subst b
  exact ⟨hb,ce.symm⟩

theorem avoid_2 {k n : Nat} {c : Code k n} (sq : Square c)
    {K : Bool → Fin n → F k} (sep : Sep c K) (q : Bool) (i : Fin n) :
    ∃ a : Option (Fin k), K q i=mask a := by
  have h₁ : ∀ a b : Fin k, a∉K q i → b∉K q i → a=b := by
    intro a b ha hb
    by_contra h
    obtain ⟨z,zi,eq⟩ := sq i a b h
    cases q
    · obtain ⟨j,hj,_,he⟩ := sep _ _ (Ne.symm zi)
      exact he (eq j (fun e => ha (e ▸ hj)) (fun e => hb (e ▸ hj))).symm
    · obtain ⟨j,_,hj,he⟩ := sep _ _ zi
      exact he (eq j (fun e => ha (e ▸ hj)) (fun e => hb (e ▸ hj)))
  classical
  by_cases h : ∀ a : Fin k, a∈K q i
  · exact ⟨none,by ext a; simp [mem_mask,h]⟩
  · push_neg at h
    obtain ⟨a,ha⟩ := h
    refine ⟨some a,?_⟩
    ext b
    rw [mem_mask,ne_eq,Option.some.injEq]
    exact ⟨fun hb e => ha (e ▸ hb),fun hb => by by_contra hn; exact hb (h₁ a b ha hn)⟩

theorem vacant {k n : Nat} {c : Code k n} {K : Bool → Fin n → F k} (sep : Sep c K)
    {q : Bool} {i : Fin n} {a : Fin k} (h : a∉K q i) (z : Fin n) : fl c i a≠c z := by
  intro eq
  by_cases iz : i=z
  · subst z
    have e := congrFun eq a
    cases e' : c i a <;> simp [fl,e'] at e
  cases q
  · obtain ⟨j,hj,_,hn⟩ := sep i z iz
    exact hn (by simpa [fl,show j≠a from fun e => h (e ▸ hj)] using congrFun eq j)
  · obtain ⟨j,_,hj,hn⟩ := sep z i (Ne.symm iz)
    exact hn (by simpa [fl,show j≠a from fun e => h (e ▸ hj)] using (congrFun eq j).symm)

theorem isolates {k n : Nat} {c : Code k n} (inj : Injective c)
    {i z : Fin n} {a : Fin k} (vac : ∀ z, fl c i a≠c z) {S : F k}
    (h : row c i (mask (some a)) ⊆ row c z S) : i=z := by
  have agree (j : Fin k) (ha : j≠a) : c i j=c z j :=
    (row_sub h j (mem_mask.mpr (by simpa [eq_comm] using ha))).2
  by_cases ha : c i a=c z a
  · apply inj
    funext j
    by_cases e : j=a
    · simpa [e] using ha
    · exact agree j e
  · exfalso
    apply vac z
    funext j
    by_cases e : j=a
    · subst j
      cases ea : c i a <;> cases ez : c z a <;> simp [ea,ez,fl] at ha ⊢
    · simpa [fl,e] using agree j e

theorem collide {k n : Nat} {c : Code k n} {K : Bool → Fin n → F k}
    (sep : Sep c K) {i z : Fin n} (ne : i≠z) (a b : Fin k)
    (ha : a∉K false i) (hb : b∉K true z) : fl c i a≠fl c z b := by
  intro h
  obtain ⟨j,hj,hk,he⟩ := sep i z ne
  exact he (by simpa [fl,show j≠a from fun e => ha (e ▸ hj),
    show j≠b from fun e => hb (e ▸ hk)] using congrFun h j)

theorem valid_skip {k n : Nat} {c : Code k n} (inj : Injective c)
    (s : Fin n → Option (Fin k))
    (vac : ∀ i a, s i=some a → ∀ z, fl c i a≠c z)
    (sep : ∀ i z a b, i≠z → s i=some a → s z=some b → fl c i a≠fl c z b) :
    Sep c (fun _ i => mask (s i)) := by
  intro i z hne
  by_contra hn
  push_neg at hn
  have hneq : c i≠c z := fun he => hne (inj he)
  have agree (x : Fin k) (hi : s i≠some x) (hz : s z≠some x) : c i x=c z x :=
    hn x (mem_mask.mpr hi) (mem_mask.mpr hz)
  have sc (j : Fin n) (a : Fin k) (alt : ∀ x, x≠a → c j x=c (if j=i then z else i) x)
      (ej : s j=some a) : False := by
    let l := if j=i then z else i
    have ne : j≠l := by dsimp [l]; split <;> simp_all
    by_cases hh : c j a=c l a
    · apply ne
      apply inj
      funext x
      by_cases e : x=a
      · simpa [e] using hh
      · exact alt x e
    · apply vac j a ej l
      funext x
      by_cases e : x=a
      · subst x
        cases ea : c j a <;> cases eb : c l a <;> simp [ea,eb,fl] at hh ⊢
      · simpa [fl,e] using alt x e
  cases hi : s i with
  | none =>
    cases hz : s z with
    | none => exact hneq (funext (fun x => agree x (by simp [hi]) (by simp [hz])))
    | some b =>
      exact sc z b (fun x e => by
        simpa [Ne.symm hne] using (agree x (by simp [hi]) (by simpa [hz,eq_comm] using e)).symm) hz
  | some a =>
    cases hz : s z with
    | none => exact sc i a (fun x e => by simpa using agree x (by simpa [hi,eq_comm] using e) (by simp [hz])) hi
    | some b =>
      by_cases ab : a=b
      · subst b
        apply sc i a _ hi
        intro x e
        simpa using agree x (by simpa [hi,eq_comm] using e) (by simpa [hz,eq_comm] using e)
      · have na : c i a≠c z a := by
          intro ea
          exact sc z b (fun x ex => by
            by_cases exa : x=a
            · simpa [Ne.symm hne,exa] using ea.symm
            · simpa [Ne.symm hne] using (agree x (by simpa [hi,eq_comm] using exa)
                (by simpa [hz,eq_comm] using ex)).symm) hz
        have nb : c i b≠c z b := by
          intro eb
          exact sc i a (fun x ex => by
            by_cases exb : x=b
            · simpa [exb] using eb
            · simpa using agree x (by simpa [hi,eq_comm] using ex)
                (by simpa [hz,eq_comm] using exb)) hi
        apply sep i z a b hne hi hz
        funext x
        by_cases xa : x=a
        · subst x
          cases ea : c i a <;> cases ez : c z a <;> simp [ea,ez,fl,ab] at na ⊢
        · by_cases xb : x=b
          · subst x
            cases ea : c i b <;> cases ez : c z b <;> simp [ea,ez,fl,xa] at nb ⊢
          · simpa [fl,xa,xb] using agree x (by simpa [hi,eq_comm] using xa)
              (by simpa [hz,eq_comm] using xb)

def normal {k n : Nat} (om : Bool → Fin n → Option (Fin k)) (i : Fin n) :=
  if om false i=om true i then om false i else none

theorem normal_some {k n : Nat} (om : Bool → Fin n → Option (Fin k)) {i : Fin n} {a : Fin k}
    (h : normal om i=some a) : ∀ b, om b i=some a := by
  unfold normal at h
  split at h
  · rename_i eq
    intro b
    cases b
    · exact h
    · exact eq.symm.trans h
  · contradiction

theorem mask_card {k : Nat} (a : Fin k) : (mask (some a)).card=k-1 := by
  have e : mask (some a)=univ.erase a := by ext b; simp [mem_mask,eq_comm]
  rw [e,Finset.card_erase_of_mem (mem_univ _),Finset.card_univ,Fintype.card_fin]

theorem drop_not_sub {k n : Nat} (c : Code k n) (i : Fin n) {a b : Fin k} (ne : a≠b) :
    ¬ row c i (mask (some a)) ⊆ row c i (mask (some b)) := by
  intro h
  exact (mem_mask.mp (row_sub h b (mem_mask.mpr (by simpa using ne))).1) rfl

theorem row_fill {k n : Nat} (c : Code k n) (i : Fin n) (a : Fin k) :
    row c i (mask (some a)) ∪ {literal c i a} = row c i (mask none) := by
  ext l
  simp only [row,mem_union,mem_singleton,mem_image,mem_mask,ne_eq,Option.some.injEq]
  constructor
  · rintro (⟨j,_,h⟩|h)
    · exact ⟨j,by simp,h⟩
    · exact ⟨a,by simp,h.symm⟩
  · rintro ⟨j,_,h⟩
    by_cases e : a=j
    · subst j
      exact Or.inr h.symm
    · exact Or.inl ⟨j,e,h⟩

def Witness {k n : Nat} (c : Code k n) (D : Circuit) (i : Fin n) (s : Option (Fin k)) :=
  ∃ w < 2*k+D.size, sig D w=row c i (mask s)

structure Move {k n : Nat} (c : Code k n) (D : Circuit) (i : Fin n) (s : Option (Fin k)) where
  keep : Nat
  dest : Nat
  missing : Fin k
  dropped : Fin k
  ne : dropped≠missing
  base_before : keep<dest
  dest_before : dest<2*k+D.size
  dest_after : 2*k≤dest
  keep_sig : sig D keep=row c i (mask (some missing))
  dest_sig : sig D dest=row c i (mask (some dropped))
  dest_vac : ∀ z, fl c i dropped≠c z
  full : s=none

theorem arrange {k n : Nat} {c : Code k n} (kb : 3≤k) (D : Circuit)
    (om : Bool → Fin n → Option (Fin k)) (i : Fin n)
    (vac : ∀ b a, om b i=some a → ∀ z, fl c i a≠c z)
    (hs : ∀ b, Witness c D i (om b i)) :
    Witness c D i (normal om i) ∨ Nonempty (Move c D i (normal om i)) := by
  classical
  by_cases he : om false i=om true i
  · left; simpa [normal,he] using hs false
  have norm : normal om i=none := by simp [normal,he]
  cases hf : om false i with
  | none => left; simpa [hf,norm] using hs false
  | some a =>
    cases ht : om true i with
    | none => left; simpa [ht,norm] using hs true
    | some b =>
      have ab : a≠b := fun e => he (hf.trans (congrArg some e) |>.trans ht.symm)
      obtain ⟨u,hu,us⟩ := hs false
      obtain ⟨v,hv,vs⟩ := hs true
      rw [hf] at us
      rw [ht] at vs
      have uv : u≠v := by
        intro h
        subst v
        exact drop_not_sub c i ab ((us.symm.trans vs).le)
      have ge (w : Nat) (x : Fin k) (hs : sig D w=row c i (mask (some x))) : 2*k≤w := by
        by_contra! h
        have eq := congrArg Finset.card ((input D ⟨w,h⟩).symm.trans hs)
        simp [row_card,mask_card] at eq
        omega
      right
      rcases lt_or_gt_of_ne uv with h|h
      · exact ⟨⟨u,v,a,b,Ne.symm ab,h,hv,ge _ _ vs,us,vs,vac true b ht,norm⟩⟩
      · exact ⟨⟨v,u,b,a,ab,h,hu,ge _ _ us,vs,us,vac false a hf,norm⟩⟩

theorem rewire {k n d : Nat} {c : Code k n} (inj : Injective c) {D : Circuit}
    (bound : D.size≤d) (back : ReadsBack (2*k) D) (hb : binary D)
    (s : Fin n → Option (Fin k))
    (plan : ∀ i, Witness c D i (s i) ∨ Nonempty (Move c D i (s i))) :
    Decodes d (Bank c (fun _ i => mask (s i))) := by
  classical
  let I := {i : Fin n // ¬ Witness c D i (s i)}
  let p : (i : I) → Move c D i.val (s i.val) :=
    fun i => Classical.choice ((plan i.val).resolve_left i.property)
  have pin : Injective (fun i : I => (p i).dest) := by
    intro i j h
    apply Subtype.ext
    apply isolates inj (p i).dest_vac
    exact ((p i).dest_sig.symm.trans ((congrArg (sig D) h).trans (p j).dest_sig)).le
  let R (w : Nat) : Option (Nat × Nat) :=
    if h : ∃ i : I, (p i).dest=w then
      some ((p h.choose).keep,(literal c h.choose.val (p h.choose).missing).val) else none
  have atDest (i : I) : R (p i).dest=some ((p i).keep,(literal c i.val (p i).missing).val) := by
    have h : ∃ j : I, (p j).dest=(p i).dest := ⟨i,rfl⟩
    have eq : h.choose=i := pin h.choose_spec
    simp only [R,dif_pos h]
    exact congrArg (fun j : I => some ((p j).keep,(literal c j.val (p j).missing).val)) eq
  have off (w : Nat) (h : (R w).isSome) : ∃ i : I, (p i).dest=w := by
    dsimp only [R] at h
    split at h
    · assumption
    · simp at h
  have earlier (w a b : Nat) (h : R w=some (a,b)) : a<w ∧ b<w := by
    obtain ⟨i,hi⟩ := off w (by simp [h])
    rw [← hi,atDest i] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨hi ▸ (p i).base_before,lt_of_lt_of_le (literal ..).isLt (hi ▸ (p i).dest_after)⟩
  obtain ⟨back',bin'⟩ := edit_valid back hb earlier
  refine ⟨edit (2*k) D R, by rwa [edit_size],back',bin',?_⟩
  intro T hT
  obtain ⟨⟨b,i⟩,_,rfl⟩ := mem_image.mp hT
  by_cases h : Witness c D i (s i)
  · obtain ⟨w,hw,eq⟩ := h
    refine ⟨w,by rwa [edit_size],?_⟩
    rw [preserved back hb R w hw ?_,eq]
    intro v hv hh
    obtain ⟨j,hj⟩ := off v hv
    rw [← hj,(p j).dest_sig,eq] at hh
    have ji : j.val=i := isolates inj (p j).dest_vac hh
    exact j.property (ji.symm ▸ ⟨w,hw,eq⟩)
  · let j : I := ⟨i,h⟩
    let M := p j
    have wkeep : (sig (edit (2*k) D R) M.keep : F (2*k)) = sig D M.keep := by
      apply preserved back hb R _ (lt_trans M.base_before M.dest_before)
      intro v hv hh
      obtain ⟨z,hz⟩ := off v hv
      rw [← hz,(p z).dest_sig,M.keep_sig] at hh
      have zi : z=j := Subtype.ext (isolates inj (p z).dest_vac hh)
      subst z
      exact drop_not_sub c i M.ne hh
    have hJ : M.dest - 2*k < (edit (2*k) D R).gates.length := by
      change M.dest-2*k < (edit (2*k) D R).size
      rw [edit_size]
      have := M.dest_before
      have := M.dest_after
      omega
    have hE : 2*k+(M.dest-2*k)=M.dest := Nat.add_sub_of_le M.dest_after
    have hg : gateAt (edit (2*k) D R) (M.dest-2*k) =
        ⟨GateOp.or,[M.keep,(literal c i M.missing).val]⟩ := by
      have hjD : M.dest-2*k<D.gates.length := by
        change M.dest-2*k<D.size
        have := M.dest_before
        have := M.dest_after
        omega
      rw [edit_gate D R _ hjD,hE,atDest j]
      rfl
    refine ⟨M.dest,by rw [edit_size]; exact M.dest_before,?_⟩
    have hK := M.base_before
    have hA := (literal c i M.missing).isLt.trans_le M.dest_after
    have eq := after (edit (2*k) D R) (M.dest-2*k) hJ _ _ hg (hE.symm ▸ hK) (hE.symm ▸ hA)
    rw [hE,wkeep,M.keep_sig,input,row_fill] at eq
    exact eq.trans (congrArg (fun x => row c i (mask x)) M.full.symm)

theorem normalize {k n d : Nat} {c : Code k n} (kb : 3≤k)
    (inj : Injective c) (sq : Square c) :
    (∃ K, Sep c K ∧ Decodes d (Bank c K)) ↔
    ∃ s : Fin n → Option (Fin k),
      (∀ i a, s i=some a → ∀ z, fl c i a≠c z) ∧
      (∀ i z a b, i≠z → s i=some a → s z=some b → fl c i a≠fl c z b) ∧
      Decodes d (Bank c (fun _ i => mask (s i))) := by
  classical
  constructor
  · rintro ⟨K,hs,D,bd,back,hb,get⟩
    choose om hom using avoid_2 sq hs
    let s := normal om
    have vac (i : Fin n) (a : Fin k) (b : Bool) (hb : om b i=some a) : a∉K b i := by
      simp [hom b i,hb,mem_mask]
    refine ⟨s,fun i a h z => vacant hs (vac i a false (normal_some om h false)) z, ?_, ?_⟩
    · intro i z a b zi hi hz
      exact collide hs zi a b (vac i a false (normal_some om hi false))
        (vac z b true (normal_some om hz true))
    · apply rewire inj bd back hb s
      intro i
      apply arrange kb D om i
      · exact fun b a h => vacant hs (vac i a b h)
      · intro b
        rw [Witness,← hom b i]
        exact get _ (mem_image_of_mem _ (mem_univ (b,i)))
  · rintro ⟨s,vac,hs,hs'⟩
    exact ⟨_,valid_skip inj s vac hs,hs'⟩

theorem row_as_filter {k n : Nat} (c : Code k n) (i : Fin n) (K : F k) :
    row c i K = univ.filter (fun l : Fin (2*k) =>
      ∃ j ∈ K, l.val=2*j.val+(if c i j then 1 else 0)) := by
  classical
  ext l
  simp only [row,mem_image,mem_filter,mem_univ,true_and]
  apply exists_congr
  intro j
  rw [← Fin.val_inj,eq_comm]
  rfl

theorem decodes_iff {p d : Nat} (S : Finset (F p)) : Decodes d S ↔
    ∃ D : Circuit, D.size ≤ d ∧ ReadsBack p D ∧
      (∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      ∀ T ∈ S, ∃ w < p+D.size, ∀ l : Fin p,
        (D.wires (List.ofFn (fun h : Fin p => decide (h = l)))).getD w false = decide (l ∈ T) := by
  have eq (D : Circuit) (w : Nat) (T : F p) :
      sig D w=T ↔ ∀ l : Fin p, wire D w l = decide (l∈T) := by
    rw [Finset.ext_iff]
    simp only [sig,mem_filter,mem_univ,true_and]
    apply forall_congr'
    intro l
    change (wire D w l=true ↔ l∈T) ↔ _
    by_cases h : l∈T <;> cases e : wire D w l <;> simp [e,h]
  simp only [Decodes,eq,binary,wire,bits]

end PEqualNP.Outside.L_lib_1710_aux

theorem PEqualNP.Outside.L_lib_1710 :
    let decoder := fun (q d : Nat) (targets : Finset (Finset (Fin (2*q)))) =>
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit, D.size ≤ d ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*q) D ∧
    (∀ g ∈ D.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ T ∈ targets, ∃ w < 2*q+D.size, ∀ l : Fin (2*q),
      (D.wires (List.ofFn (fun h : Fin (2*q) => decide (h = l)))).getD w false = decide (l ∈ T)
∀ k n d : Nat, 3 ≤ k → ∀ code : Fin n → Fin k → Bool, Function.Injective code →
  (∀ (i : Fin n) (a b : Fin k), a ≠ b →
    ∃ z : Fin n, z ≠ i ∧ ∀ h : Fin k, h ≠ a → h ≠ b → code z h = code i h) →
  let bank := fun (keep : Bool → Fin n → Finset (Fin k)) =>
    Finset.univ.image (fun entry : Bool × Fin n =>
      Finset.univ.filter (fun l : Fin (2*k) => ∃ j ∈ keep entry.1 entry.2,
        l.val = 2*j.val + (if code entry.2 j then 1 else 0)))
  let flip := fun (i : Fin n) (a h : Fin k) =>
    if h = a then !(code i h) else code i h
  (∃ keep : Bool → Fin n → Finset (Fin k),
    (∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j) ∧
    decoder k d (bank keep)) ↔
  ∃ skipCoord : Fin n → Option (Fin k),
    (∀ i a, skipCoord i = some a → ∀ z, flip i a ≠ code z) ∧
    (∀ i z a b, i ≠ z → skipCoord i = some a → skipCoord z = some b → flip i a ≠ flip z b) ∧
    decoder k d (bank (fun _ i => Finset.univ.filter (fun j => skipCoord i ≠ some j))) := by
  dsimp only
  intro k n d kb c inj sq
  have h := PEqualNP.Outside.L_lib_1710_aux.normalize (d := d) kb inj sq
  simp only [PEqualNP.Outside.L_lib_1710_aux.decodes_iff,
    PEqualNP.Outside.L_lib_1710_aux.Sep, PEqualNP.Outside.L_lib_1710_aux.fl,
    PEqualNP.Outside.L_lib_1710_aux.Bank, PEqualNP.Outside.L_lib_1710_aux.mask,
    PEqualNP.Outside.L_lib_1710_aux.row_as_filter] at h
  classical
  exact h
