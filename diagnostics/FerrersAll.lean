import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_25454.Normalize
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

noncomputable section
local instance : DecidableEq GateOp := Classical.decEq _

def legal (g : Gate) : Prop := g.op ∈ ({GateOp.and,GateOp.or}:Set GateOp) ∧ g.inputs.length≤2
def clean (n : Nat) (g : Gate) : Gate :=
  if g.op=.and then
    if ∀ i∈g.inputs, i<n then g else ⟨.or,[]⟩
  else ⟨.or,g.inputs.filter (fun i => decide (i<n))⟩

theorem good (n : Nat) (g : Gate) (hg : legal g) : legal (clean n g) := by
  unfold clean
  split
  · split
    · exact hg
    · simp [legal]
  · exact ⟨by simp,(List.length_filter_le ..).trans hg.2⟩
theorem prev (n : Nat) (g : Gate) : ∀ i∈(clean n g).inputs,i<n := by
  unfold clean
  split
  · split
    · assumption
    · simp
  · simp

def val (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map (fun i => w.getD i false))
theorem agrees (w : List Bool) (g : Gate) (hg : legal g) : val w (clean w.length g)=val w g := by
  unfold clean
  by_cases ha : g.op=.and
  · rw [if_pos ha]
    split
    · rfl
    · rename_i bad
      apply Bool.eq_iff_iff.mpr
      simp only [val,ha,GateOp.eval,List.map_nil,List.any_nil,Bool.false_eq_true,false_iff,
        List.all_eq_true,List.mem_map]
      intro hh
      apply bad
      intro i hi
      by_contra! large
      have hz : w.getD i false=false := List.getD_eq_default _ _ large
      have := hh false ⟨i,hi,hz⟩
      cases this
  · rw [if_neg ha]
    have hop : g.op=.or := by
      have oh := hg.1
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at oh
      exact oh.resolve_left ha
    apply Bool.eq_iff_iff.mpr
    simp only [val,hop,GateOp.eval,List.any_eq_true,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨v,⟨i,⟨hi,_⟩,e⟩,hv⟩;exact ⟨v,⟨i,hi,e⟩,hv⟩
    · rintro ⟨v,⟨i,hi,rfl⟩,hv⟩
      refine ⟨_,⟨i,⟨hi,?_⟩,rfl⟩,hv⟩
      by_contra! large
      rw [List.getD_eq_default _ _ large] at hv
      cases hv

def norm (n : Nat) : List Gate → List Gate
  | [] => []
  | g::gs => clean n g :: norm (n+1) gs
theorem nlen (n : Nat) (gs : List Gate) : (norm n gs).length=gs.length := by
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih => simp [norm,ih]
theorem nlegal (n : Nat) (gs : List Gate) (h : ∀g∈gs,legal g) : ∀g∈norm n gs,legal g := by
  induction gs generalizing n with
  | nil => simp [norm]
  | cons g gs ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · apply good; exact h _ (by simp)
    · exact ih (n+1) (fun a ha => h a (List.mem_cons_of_mem _ ha)) z hz
theorem nback (n : Nat) (gs : List Gate) (j : Nat) (hj : j < (norm n gs).length) :
    ∀i∈((norm n gs)[j]).inputs,i<n+j := by
  induction gs generalizing n j with
  | nil => simp [norm] at hj
  | cons g gs ih =>
    cases j with
    | zero => simpa [norm] using prev n g
    | succ j =>
      have hj' : j < (norm (n+1) gs).length := by simpa [norm] using hj
      simpa only [norm,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 j] using ih (n+1) j hj'
def run (w : List Bool) (gs : List Gate) := gs.foldl (fun a g=>a++[val a g]) w
theorem simulate (gs : List Gate) (h : ∀g∈gs,legal g) (w : List Bool) :
    run w (norm w.length gs)=run w gs := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have e := agrees w g (h g (by simp))
    change run (w++[val w (clean w.length g)]) (norm (w.length+1) gs) = run (w++[val w g]) gs
    rw [e]
    simpa only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] using
      ih (fun a ha=>h a (List.mem_cons_of_mem _ ha)) (w++[val w g])

def Checked {r c : Nat} (G : Fin r → Fin c → Bool) (s : Nat) :=
  ∃ C : Circuit, Monotone2 C ∧ ReadsBack (r+c) C ∧ C.size≤s ∧ Represents G C
theorem checked_iff {r c s : Nat} {G : Fin r → Fin c → Bool} : Checked G s ↔ RepSizeAtMost G s := by
  constructor
  · rintro ⟨C,hm,_,hs,hg⟩; exact ⟨C,hm,hs,hg⟩
  · rintro ⟨C,hm,hs,hg⟩
    let gs:=norm (r+c) C.gates
    refine ⟨⟨gs,C.output⟩,nlegal _ _ hm,?_,?_,?_⟩
    · intro j hj i hi
      change i ∈ (gs.getD j _).inputs at hi
      rw [List.getD_eq_getElem _ _ hj] at hi
      exact nback _ _ j hj i hi
    · simpa [Circuit.size,gs,nlen] using hs
    · intro u v
      rw [←hg u v]
      let w:=oneEach u v
      have hw : w.length=r+c := by simp [w,oneEach]
      change (run w gs).getD C.output false=(run w C.gates).getD C.output false
      rw [show gs=norm w.length C.gates from by simp [gs,hw],simulate _ hm]
end
end PEqualNP.Outside.L_meta_25454.Normalize



open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_25454.Fiber

private theorem wires_append (gs hs : List Gate) (out : ℕ) (x : List Bool) :
    (⟨gs ++ hs, out⟩ : Circuit).wires x =
      hs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        ((⟨gs, 0⟩ : Circuit).wires x) := by
  simp [Circuit.wires, List.foldl_append]

private theorem wires_length (gs : List Gate) (out : ℕ) (x : List Bool) :
    ((⟨gs, out⟩ : Circuit).wires x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    simp [Circuit.wires, List.foldl_append] at ih ⊢
    omega

private theorem wires_getD_prefix (gs hs : List Gate) (x : List Bool) (i : ℕ)
    (hi : i < x.length + gs.length) :
    ((⟨gs ++ hs, 0⟩ : Circuit).wires x).getD i false =
      ((⟨gs, 0⟩ : Circuit).wires x).getD i false := by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs g ih =>
    have hlen : i < ((⟨gs ++ hs, 0⟩ : Circuit).wires x).length := by
      rw [wires_length, List.length_append]; omega
    rw [← List.append_assoc, wires_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]
    exact ih

private theorem oneEach_length {r c : ℕ} (u : Fin r) (v : Fin c) :
    (oneEach u v).length = r + c := by
  simp [oneEach]

private theorem oneEach_getD_left {r c : ℕ} (u : Fin r) (v : Fin c) (i : ℕ) (hi : i < r) :
    (oneEach u v).getD i false = decide (u.val = i) := by
  simp [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi, Fin.ext_iff, eq_comm]

private theorem oneEach_getD_right {r c : ℕ} (u : Fin r) (v : Fin c) (j : ℕ) (hj : j < c) :
    (oneEach u v).getD (r + j) false = decide (v.val = j) := by
  simp [oneEach, List.getD_eq_getElem?_getD, hj, Fin.ext_iff, eq_comm]

private theorem list_any_congr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem map_gates_sim (L1 M : ℕ) (ρ : ℕ → ℕ) (gs : List Gate) (x W2 : List Bool)
    (hxlen : x.length = L1)
    (hM : W2.length + gs.length ≤ M)
    (hρ_in : ∀ i < L1, (ρ i < W2.length ∧ W2.getD (ρ i) false = x.getD i false) ∨
                       (M ≤ ρ i ∧ x.getD i false = false))
    (hρ_ge : ∀ i, L1 ≤ i → ρ i = i - L1 + W2.length) :
    ∀ (i : ℕ),
      ((⟨gs.map (fun g => ⟨g.op, g.inputs.map ρ⟩), 0⟩ : Circuit).wires W2).getD (ρ i) false =
        ((⟨gs, 0⟩ : Circuit).wires x).getD i false := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro i
    simp only [List.map_nil, Circuit.wires, List.foldl_nil]
    by_cases hi : i < L1
    · rcases hρ_in i hi with ⟨_, heq⟩ | ⟨hge, hfalse⟩
      · exact heq
      · have : W2.length ≤ ρ i := by simp at hM; omega
        rw [hfalse, List.getD_eq_getElem?_getD, List.getElem?_eq_none this]; rfl
    · have h1 : L1 ≤ i := by omega
      have h2 : W2.length ≤ ρ i := by rw [hρ_ge i h1]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : x.length ≤ i),
        List.getElem?_eq_none h2]
  | append_singleton gs g ih =>
    intro i
    have hM' : W2.length + gs.length ≤ M := by simp at hM; omega
    have ih' := ih hM'
    set gs' : List Gate := gs.map (fun g => ⟨g.op, g.inputs.map ρ⟩)
    set g' : Gate := ⟨g.op, g.inputs.map ρ⟩
    have hmap : (gs ++ [g]).map (fun g => ⟨g.op, g.inputs.map ρ⟩) = gs' ++ [g'] := by
      simp [gs', g']
    rw [hmap, wires_append, wires_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set W1 := (⟨gs, 0⟩ : Circuit).wires x
    set W2' := (⟨gs', 0⟩ : Circuit).wires W2
    have hW1len : W1.length = L1 + gs.length := by rw [wires_length, hxlen]
    have hW2'len : W2'.length = W2.length + gs.length := by
      rw [wires_length]; simp [gs']
    have hval_eq : g'.op.eval (g'.inputs.map fun k => W2'.getD k false) =
        g.op.eval (g.inputs.map fun k => W1.getD k false) := by
      simp only [g', List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      exact ih' k
    rw [hval_eq]
    by_cases hi_lt : i < L1 + gs.length
    · by_cases h1 : i < L1
      · rcases hρ_in i h1 with ⟨hρlt, _⟩ | ⟨hρge, hfalse⟩
        · have hL : ∀ (l : List Bool) (a : Bool) (k : ℕ), k < l.length →
              (l ++ [a]).getD k false = l.getD k false := by
            intro l a k hk
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]
          rw [hL W2' _ (ρ i) (by omega), hL W1 _ i (by omega)]
          exact ih' i
        · have hW2_ge : (W2' ++ [g.op.eval (g.inputs.map fun k => W1.getD k false)]).length ≤ ρ i := by
            simp only [List.length_append, List.length_singleton, hW2'len]
            simp at hM; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hW2_ge]
          simp only [Option.getD_none]
          have hW1_get : (W1 ++ [g.op.eval (g.inputs.map fun k => W1.getD k false)]).getD i false = x.getD i false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < W1.length),
              ← List.getD_eq_getElem?_getD]
            have hpre := wires_getD_prefix [] gs x i (by simpa [hxlen] using h1)
            simpa [W1, Circuit.wires] using hpre
          rw [hW1_get, hfalse]
      · have hρi_lt : ρ i < W2'.length := by rw [hρ_ge i (by omega)]; omega
        have hL : ∀ (l : List Bool) (a : Bool) (k : ℕ), k < l.length →
            (l ++ [a]).getD k false = l.getD k false := by
          intro l a k hk
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]
        rw [hL W2' _ (ρ i) hρi_lt, hL W1 _ i (by omega)]
        exact ih' i
    · by_cases hi_eq : i = L1 + gs.length
      · subst hi_eq
        have hρi_eq : ρ (L1 + gs.length) = W2'.length := by
          rw [hρ_ge _ (by omega)]; omega
        rw [hρi_eq, ← hW1len]
        simp [List.getD_eq_getElem?_getD]
      · have hρi_gt : W2'.length + 1 ≤ ρ i := by
          rw [hρ_ge i (by omega)]; omega
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp [hW1len]; omega : (W1 ++ [_]).length ≤ i),
          List.getElem?_eq_none (by simp [hW2'len]; omega : (W2' ++ [_]).length ≤ ρ i)]

private def orFold (base : ℕ) : ℕ → List Gate → List ℕ → List Gate × ℕ
  | acc, gs, [] => (gs, acc)
  | acc, gs, w :: ws => orFold base (base + gs.length) (gs ++ [⟨.or, [acc, w]⟩]) ws

private theorem orFold_spec (base : ℕ) (ws : List ℕ) :
    ∀ (acc : ℕ) (gs : List Gate),
      acc < base + gs.length →
      (∀ w ∈ ws, w < base + gs.length) →
      (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) →
      let (gs', out) := orFold base acc gs ws
      gs'.length = gs.length + ws.length ∧
      (∀ g ∈ gs', (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
      out < base + gs'.length ∧
      ∀ (W : List Bool), W.length = base →
        ((⟨gs', 0⟩ : Circuit).wires W).getD out false =
          (((⟨gs, 0⟩ : Circuit).wires W).getD acc false ||
            ws.any (fun i => ((⟨gs, 0⟩ : Circuit).wires W).getD i false)) := by
  induction ws with
  | nil =>
    intro acc gs hacc _ hmono
    simp only [orFold, List.length_nil, add_zero, List.any_nil, Bool.or_false]
    exact ⟨trivial, hmono, hacc, fun _ _ => trivial⟩
  | cons w ws ih =>
    intro acc gs hacc hws hmono
    have hw : w < base + gs.length := hws w (List.mem_cons_self)
    let gNew : Gate := ⟨.or, [acc, w]⟩
    let gs1 := gs ++ [gNew]
    have hgs1_len : gs1.length = gs.length + 1 := by simp [gs1]
    have hmono1 : ∀ g ∈ gs1, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
      intro g hg
      rw [List.mem_append] at hg
      rcases hg with hg | hg
      · exact hmono g hg
      · simp only [List.mem_singleton] at hg; subst hg; simp [gNew]
    have hrec := ih (base + gs.length) gs1 (by omega)
      (fun w' hw' => by have := hws w' (List.mem_cons_of_mem _ hw'); omega) hmono1
    simp only [orFold]
    rcases hor : orFold base (base + gs.length) gs1 ws with ⟨gs', out⟩
    rw [hor] at hrec
    rcases hrec with ⟨hlen', hmono', hout', heval'⟩
    refine ⟨by simp only [List.length_cons]; omega, hmono', hout', ?_⟩
    intro W hWlen
    rw [heval' W hWlen]
    have hstep_val : ((⟨gs1, 0⟩ : Circuit).wires W).getD (base + gs.length) false =
        (((⟨gs, 0⟩ : Circuit).wires W).getD acc false || ((⟨gs, 0⟩ : Circuit).wires W).getD w false) := by
      have hlen_gs : ((⟨gs, 0⟩ : Circuit).wires W).length = base + gs.length := by
        rw [wires_length, hWlen]
      simp only [gs1, gNew, wires_append, List.foldl_cons, List.foldl_nil, GateOp.eval,
        List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
      rw [← hlen_gs, List.getD_eq_getElem?_getD]
      simp
    have hany_eq : ws.any (fun i => ((⟨gs1, 0⟩ : Circuit).wires W).getD i false) =
        ws.any (fun i => ((⟨gs, 0⟩ : Circuit).wires W).getD i false) := by
      apply list_any_congr
      intro i hi
      exact wires_getD_prefix gs [gNew] W i (by rw [hWlen]; exact hws i (List.mem_cons_of_mem _ hi))
    rw [hstep_val, hany_eq]
    simp only [List.any_cons, Bool.or_assoc]

private def orChain (base : ℕ) : List ℕ → List Gate × ℕ
  | [] => ([], 0)
  | w :: ws => orFold base w [] ws

private theorem orChain_spec (base : ℕ) (l : List ℕ) (hne : l ≠ [])
    (hlt : ∀ w ∈ l, w < base) :
    let (gs, out) := orChain base l
    gs.length = l.length - 1 ∧
    (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
    out < base + gs.length ∧
    ∀ (W : List Bool), W.length = base →
      ((⟨gs, 0⟩ : Circuit).wires W).getD out false = l.any (fun i => W.getD i false) := by
  cases l with
  | nil => contradiction
  | cons w ws =>
    simp only [orChain]
    have h := orFold_spec base ws w [] (by simpa using hlt w (List.mem_cons_self))
      (fun w' hw' => by simpa using hlt w' (List.mem_cons_of_mem _ hw')) (by simp)
    rcases hor : orFold base w [] ws with ⟨gs, out⟩
    rw [hor] at h
    rcases h with ⟨hlen, hmono, hout, heval⟩
    refine ⟨by simp [hlen], hmono, hout, fun W hWlen => ?_⟩
    simpa [Circuit.wires, List.any_cons] using heval W hWlen

private def fiberList (off : ℕ) {a b : ℕ} (f : Fin a → Fin b) (k : ℕ) : List ℕ :=
  (List.finRange a).filterMap (fun u => if (f u).val = k then some (off + u.val) else none)

private theorem fiberList_sum {a b : ℕ} (off : ℕ) (f : Fin a → Fin b) (l : List (Fin a)) :
    ∑ k ∈ Finset.range b, (l.filterMap (fun u => if (f u).val = k then some (off + u.val) else none)).length = l.length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have hsplit : ∀ k, ((x :: t).filterMap (fun u => if (f u).val = k then some (off + u.val) else none)).length =
        (if (f x).val = k then 1 else 0) +
        (t.filterMap (fun u => if (f u).val = k then some (off + u.val) else none)).length := by
      intro k; by_cases h : (f x).val = k <;> simp [h, Nat.add_comm]
    simp_rw [hsplit, Finset.sum_add_distrib, ih]
    have hmem : (f x).val ∈ Finset.range b := Finset.mem_range.mpr (f x).isLt
    simp [Finset.sum_ite_eq, hmem, Nat.add_comm]

private def buildFibers (base0 off : ℕ) {a b : ℕ} (f : Fin a → Fin b) : ℕ → List Gate × List ℕ
  | 0 => ([], [])
  | k + 1 =>
    let (gs, ws) := buildFibers base0 off f k
    let (gsK, wK) := orChain (base0 + gs.length) (fiberList off f k)
    (gs ++ gsK, ws ++ [wK])

private theorem buildFibers_spec (base0 off : ℕ) {a b : ℕ} (f : Fin a → Fin b)
    (hf : Function.Surjective f) (hoff : off + a ≤ base0) (k : ℕ) (hk : k ≤ b) :
    let (gs, ws) := buildFibers base0 off f k
    gs.length + k = ∑ i ∈ Finset.range k, (fiberList off f i).length ∧
    ws.length = k ∧
    (∀ w ∈ ws, w < base0 + gs.length) ∧
    (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
    ∀ (W : List Bool), W.length = base0 →
      ∀ (i : ℕ), i < k →
        ((⟨gs, 0⟩ : Circuit).wires W).getD (ws.getD i 0) false =
          (fiberList off f i).any (fun idx => W.getD idx false) := by
  induction k with
  | zero => simp [buildFibers]
  | succ k ih =>
    have ih' := ih (by omega)
    rcases hbf : buildFibers base0 off f k with ⟨gs, ws⟩
    rw [hbf] at ih'
    rcases ih' with ⟨hlen_gs, hlen_ws, hws_lt, hmono_gs, heval_gs⟩
    obtain ⟨u0, hu0⟩ := hf ⟨k, by omega⟩
    have hne : fiberList off f k ≠ [] := by
      intro hemp
      have hmem : off + u0.val ∈ fiberList off f k := by
        simp only [fiberList, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨u0, by simp [hu0]⟩
      rw [hemp] at hmem; simp at hmem
    have hlt : ∀ w ∈ fiberList off f k, w < base0 + gs.length := by
      intro w hw
      simp only [fiberList, List.mem_filterMap, List.mem_finRange, true_and] at hw
      rcases hw with ⟨u, hu⟩
      split_ifs at hu with h
      · simp at hu; omega
    have hpos : 1 ≤ (fiberList off f k).length := List.length_pos_of_ne_nil hne
    have hor := orChain_spec (base0 + gs.length) (fiberList off f k) hne hlt
    rcases hoc : orChain (base0 + gs.length) (fiberList off f k) with ⟨gsK, wK⟩
    rw [hoc] at hor
    rcases hor with ⟨hlen_K, hmono_K, hwK_lt, heval_K⟩
    simp only [buildFibers, hbf, hoc]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, Finset.sum_range_succ]; omega
    · simp [hlen_ws]
    · intro w hw
      rw [List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · have := hws_lt w hw; rw [List.length_append]; omega
      · rw [List.length_append]; omega
    · intro g hg
      rw [List.mem_append] at hg
      rcases hg with hg | hg
      · exact hmono_gs g hg
      · exact hmono_K g hg
    · intro W hWlen i hi
      by_cases hik : i < k
      · have hget_w : (ws ++ [wK]).getD i 0 = ws.getD i 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < ws.length)]
        rw [hget_w]
        have hw_lt : ws.getD i 0 < W.length + gs.length := by
          rw [hWlen]
          have hmem : ws.getD i 0 ∈ ws := by
            rw [show ws.getD i 0 = ws[i] by simp [List.getD_eq_getElem?_getD, show i < ws.length by omega]]
            exact List.getElem_mem _
          exact hws_lt _ hmem
        rw [wires_getD_prefix gs gsK W _ hw_lt]
        exact heval_gs W hWlen i hik
      · have hieq : i = k := by omega
        subst hieq
        have hget_w : (ws ++ [wK]).getD i 0 = wK := by
          rw [← hlen_ws, List.getD_eq_getElem?_getD]; simp
        rw [hget_w]
        set W1 := (⟨gs, 0⟩ : Circuit).wires W
        have hW1len : W1.length = base0 + gs.length := by rw [wires_length, hWlen]
        have hwa : (⟨gs ++ gsK, 0⟩ : Circuit).wires W = (⟨gsK, 0⟩ : Circuit).wires W1 := by
          simp [W1, Circuit.wires, List.foldl_append]
        rw [hwa, heval_K W1 hW1len]
        apply list_any_congr
        intro idx hidx
        have hidx_lt : idx < base0 := by
          simp only [fiberList, List.mem_filterMap, List.mem_finRange, true_and] at hidx
          rcases hidx with ⟨u, hu⟩
          split_ifs at hu with h
          · simp at hu; omega
        have h1 := wires_getD_prefix [] gs W idx (by simpa [hWlen] using hidx_lt)
        simpa [W1, Circuit.wires] using h1

end PEqualNP.Outside.L_meta_25454.Fiber

open PEqualNP.Outside.L_meta_25454.Fiber

theorem PEqualNP.Outside.L_meta_25454.Fiber.maps : (∀ (n m n0 m0 s t : ℕ) (Q : Fin n0 → Fin m0 → Bool) (f : Fin n → Fin n0) (g : Fin m → Fin m0), Function.Surjective f → Function.Surjective g → (PEqualNP.Represents.RepSizeAtMost Q s → PEqualNP.Represents.RepSizeAtMost (fun (u : Fin n) (v : Fin m) => Q (f u) (g v)) (s + (n - n0) + (m - m0))) ∧ ((∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ t ∧ PEqualNP.Represents.Represents (fun (u : Fin n) (v : Fin m) => Q (f u) (g v)) C) → ∃ C' : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C' ∧ C'.size ≤ t ∧ PEqualNP.Represents.Represents Q C')) := by
  intro n m n0 m0 s t Q f g hf hg
  constructor
  ·
    rintro ⟨C, hmonoC, hsizeC, hrepC⟩
    have hbfL := buildFibers_spec (n + m) 0 f hf (by omega) n0 le_rfl
    rcases hL : buildFibers (n + m) 0 f n0 with ⟨gsL, wsL⟩
    rw [hL] at hbfL
    rcases hbfL with ⟨hlen_gsL, hlen_wsL, hwsL_lt, hmono_gsL, heval_gsL⟩
    have hsumL : ∑ i ∈ Finset.range n0, (fiberList 0 f i).length = n := by
      simpa [fiberList] using fiberList_sum 0 f (List.finRange n)
    have hgsL_len : gsL.length = n - n0 := by omega
    have hbfR := buildFibers_spec (n + m + gsL.length) n g hg (by omega) m0 le_rfl
    rcases hR : buildFibers (n + m + gsL.length) n g m0 with ⟨gsR, wsR⟩
    rw [hR] at hbfR
    rcases hbfR with ⟨hlen_gsR, hlen_wsR, hwsR_lt, hmono_gsR, heval_gsR⟩
    have hsumR : ∑ i ∈ Finset.range m0, (fiberList n g i).length = m := by
      simpa [fiberList] using fiberList_sum n g (List.finRange m)
    have hgsR_len : gsR.length = m - m0 := by omega
    let base2 := n + m + gsL.length + gsR.length
    let ρ : ℕ → ℕ := fun i =>
      if i < n0 then wsL.getD i 0
      else if i < n0 + m0 then wsR.getD (i - n0) 0
      else i - (n0 + m0) + base2
    let gsC : List Gate := C.gates.map (fun gt => ⟨gt.op, gt.inputs.map ρ⟩)
    refine ⟨(⟨gsL ++ gsR ++ gsC, ρ C.output⟩ : Circuit), ?_, ?_, ?_⟩
    · intro gt hgt
      simp only [List.mem_append, gsC, List.mem_map] at hgt
      rcases hgt with (h | h) | ⟨gt0, hgt0, rfl⟩
      · exact hmono_gsL gt h
      · exact hmono_gsR gt h
      · have ⟨hop, hlen⟩ := hmonoC gt0 hgt0
        exact ⟨hop, by simpa using hlen⟩
    · simp only [Circuit.size, List.length_append, gsC, List.length_map]
      simp only [Circuit.size] at hsizeC
      omega
    · intro u v
      simp only [Circuit.eval]
      set W1 := (⟨gsL, 0⟩ : Circuit).wires (oneEach u v)
      have hW1len : W1.length = n + m + gsL.length := by rw [wires_length, oneEach_length]
      set W2 := (⟨gsL ++ gsR, 0⟩ : Circuit).wires (oneEach u v)
      have hW2eq : W2 = (⟨gsR, 0⟩ : Circuit).wires W1 := by
        simp [W2, W1, Circuit.wires, List.foldl_append]
      have hW2len : W2.length = base2 := by rw [wires_length, oneEach_length, List.length_append]; omega
      have hwa : (⟨gsL ++ gsR ++ gsC, ρ C.output⟩ : Circuit).wires (oneEach u v) =
          (⟨gsC, 0⟩ : Circuit).wires W2 := by
        simp [W2, Circuit.wires, List.foldl_append]
      rw [hwa]
      have hsim := map_gates_sim (n0 + m0) (base2 + C.gates.length) ρ C.gates
        (oneEach (f u) (g v)) W2 (oneEach_length (f u) (g v)) (by rw [hW2len])
        (fun i hi => by
          left
          by_cases hi1 : i < n0
          · have hρ : ρ i = wsL.getD i 0 := by simp [ρ, hi1]
            rw [hρ]
            have hmem : wsL.getD i 0 ∈ wsL := by
              rw [show wsL.getD i 0 = wsL[i] by simp [List.getD_eq_getElem?_getD, show i < wsL.length by omega]]
              exact List.getElem_mem _
            have hlt : wsL.getD i 0 < n + m + gsL.length := hwsL_lt _ hmem
            refine ⟨by rw [hW2len]; omega, ?_⟩
            rw [show W2.getD (wsL.getD i 0) false = W1.getD (wsL.getD i 0) false from
              wires_getD_prefix gsL gsR (oneEach u v) _ (by rw [oneEach_length]; exact hlt)]
            rw [heval_gsL (oneEach u v) (oneEach_length u v) i hi1]
            rw [oneEach_getD_left (f u) (g v) i hi1]
            apply Bool.eq_iff_iff.mpr
            simp only [fiberList, List.any_eq_true, List.mem_filterMap, List.mem_finRange, true_and,
              decide_eq_true_eq, zero_add]
            constructor
            · rintro ⟨w, ⟨u', hu'⟩, hw⟩
              split_ifs at hu' with h
              · simp at hu'; subst hu'
                rw [oneEach_getD_left u v u'.val u'.isLt] at hw
                simp at hw
                have huu : u = u' := Fin.ext hw
                subst huu; exact h
            · intro hfu
              exact ⟨u.val, ⟨u, by simp [hfu]⟩, by rw [oneEach_getD_left u v u.val u.isLt]; simp⟩
          · have hi2 : i < n0 + m0 := hi
            have hρ : ρ i = wsR.getD (i - n0) 0 := by simp [ρ, hi1, hi2]
            rw [hρ]
            have hmem : wsR.getD (i - n0) 0 ∈ wsR := by
              rw [show wsR.getD (i - n0) 0 = wsR[i - n0] by simp [List.getD_eq_getElem?_getD, show i - n0 < wsR.length by omega]]
              exact List.getElem_mem _
            have hlt : wsR.getD (i - n0) 0 < base2 := hwsR_lt _ hmem
            refine ⟨by rw [hW2len]; exact hlt, ?_⟩
            rw [hW2eq, heval_gsR W1 hW1len (i - n0) (by omega)]
            have hsub : n0 + (i - n0) = i := by omega
            rw [← hsub, oneEach_getD_right (f u) (g v) (i - n0) (by omega)]
            apply Bool.eq_iff_iff.mpr
            simp only [fiberList, List.any_eq_true, List.mem_filterMap, List.mem_finRange, true_and,
              decide_eq_true_eq]
            constructor
            · rintro ⟨w, ⟨v', hv'⟩, hw⟩
              split_ifs at hv' with h
              · simp at hv'; subst hv'
                have hw1 : W1.getD (n + v'.val) false = (oneEach u v).getD (n + v'.val) false := by
                  have hpre := wires_getD_prefix [] gsL (oneEach u v) (n + v'.val) (by rw [oneEach_length]; omega)
                  simpa [W1, Circuit.wires] using hpre
                rw [hw1, oneEach_getD_right u v v'.val v'.isLt] at hw
                simp at hw
                have hvv : v = v' := Fin.ext hw
                subst hvv; simp at h; exact h
            · intro hgv
              refine ⟨n + v.val, ⟨v, by simp [hgv]⟩, ?_⟩
              have hw1 : W1.getD (n + v.val) false = (oneEach u v).getD (n + v.val) false := by
                have hpre := wires_getD_prefix [] gsL (oneEach u v) (n + v.val) (by rw [oneEach_length]; omega)
                simpa [W1, Circuit.wires] using hpre
              rw [hw1, oneEach_getD_right u v v.val v.isLt]; simp)
        (fun i hi => by
          have h1 : ¬ i < n0 := by omega
          have h2 : ¬ i < n0 + m0 := by omega
          simp [ρ, h1, h2, hW2len])
      rw [hsim C.output]
      exact hrepC (f u) (g v)
  ·
    rintro ⟨C, hfanC, hsizeC, hrepC⟩
    classical
    let fi : Fin n0 → Fin n := fun u0 => Classical.choose (hf u0)
    let gi : Fin m0 → Fin m := fun v0 => Classical.choose (hg v0)
    have hfi : ∀ u0, f (fi u0) = u0 := fun u0 => Classical.choose_spec (hf u0)
    have hgi : ∀ v0, g (gi v0) = v0 := fun v0 => Classical.choose_spec (hg v0)
    let bad := n0 + m0 + C.gates.length
    let σ : ℕ → ℕ := fun i =>
      if h1 : i < n then
        if h2 : ∃ u0 : Fin n0, (fi u0).val = i then (Classical.choose h2).val else bad
      else if h3 : i < n + m then
        if h4 : ∃ v0 : Fin m0, (gi v0).val = i - n then n0 + (Classical.choose h4).val else bad
      else i - (n + m) + (n0 + m0)
    let gs' : List Gate := C.gates.map (fun gt => ⟨gt.op, gt.inputs.map σ⟩)
    refine ⟨(⟨gs', σ C.output⟩ : Circuit), ?_, ?_, ?_⟩
    · intro gt hgt
      simp only [gs', List.mem_map] at hgt
      rcases hgt with ⟨gt0, hgt0, rfl⟩
      have ⟨hop, hlen⟩ := hfanC gt0 hgt0
      exact ⟨hop, by simpa using hlen⟩
    · simp only [Circuit.size, gs', List.length_map]
      exact hsizeC
    · intro u0 v0
      simp only [Circuit.eval]
      have hsim := map_gates_sim (n + m) bad σ C.gates (oneEach (fi u0) (gi v0)) (oneEach u0 v0)
        (oneEach_length (fi u0) (gi v0)) (by rw [oneEach_length])
        (fun i hi => by
          by_cases h1 : i < n
          · by_cases h2 : ∃ u' : Fin n0, (fi u').val = i
            · left
              have hσ : σ i = (Classical.choose h2).val := by simp [σ, h1, h2]
              rw [hσ]
              set u' := Classical.choose h2
              have hu' : (fi u').val = i := Classical.choose_spec h2
              refine ⟨by rw [oneEach_length]; omega, ?_⟩
              rw [oneEach_getD_left u0 v0 u'.val u'.isLt, oneEach_getD_left (fi u0) (gi v0) i h1]
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq]
              constructor
              · intro heq; have h0 : u0 = u' := Fin.ext heq; subst h0; exact hu'
              · intro heq
                have hfi_eq : fi u0 = fi u' := Fin.ext (heq.trans hu'.symm)
                have := congrArg f hfi_eq
                rw [hfi, hfi] at this
                exact congrArg Fin.val this
            · right
              have hσ : σ i = bad := by simp [σ, h1, h2]
              rw [hσ, oneEach_getD_left (fi u0) (gi v0) i h1]
              refine ⟨le_rfl, ?_⟩
              simp only [decide_eq_false_iff_not]
              intro heq; exact h2 ⟨u0, heq⟩
          · have h3 : i < n + m := hi
            by_cases h4 : ∃ v' : Fin m0, (gi v').val = i - n
            · left
              have hσ : σ i = n0 + (Classical.choose h4).val := by simp [σ, h1, h3, h4]
              rw [hσ]
              set v' := Classical.choose h4
              have hv' : (gi v').val = i - n := Classical.choose_spec h4
              refine ⟨by rw [oneEach_length]; omega, ?_⟩
              have hsub : n + (i - n) = i := by omega
              rw [oneEach_getD_right u0 v0 v'.val v'.isLt, ← hsub,
                  oneEach_getD_right (fi u0) (gi v0) (i - n) (by omega)]
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq]
              constructor
              · intro heq; have h0 : v0 = v' := Fin.ext heq; subst h0; exact hv'
              · intro heq
                have hgi_eq : gi v0 = gi v' := Fin.ext (heq.trans hv'.symm)
                have := congrArg g hgi_eq
                rw [hgi, hgi] at this
                exact congrArg Fin.val this
            · right
              have hσ : σ i = bad := by simp [σ, h1, h3, h4]
              have hsub : n + (i - n) = i := by omega
              rw [hσ, ← hsub, oneEach_getD_right (fi u0) (gi v0) (i - n) (by omega)]
              refine ⟨le_rfl, ?_⟩
              simp only [decide_eq_false_iff_not]
              intro heq; exact h4 ⟨v0, heq⟩)
        (fun i hi => by
          have h1 : ¬ i < n := by omega
          have h3 : ¬ i < n + m := by omega
          simp [σ, h1, h3, oneEach_length])
      have hres := hsim C.output
      change ((⟨gs', σ C.output⟩ : Circuit).wires (oneEach u0 v0)).getD (σ C.output) false =
        C.eval (oneEach (fi u0) (gi v0)) at hres
      rw [hres, hrepC (fi u0) (gi v0)]; dsimp only; rw [hfi, hgi]




open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_25454.Frame

private theorem wires_append (gs hs : List Gate) (out : ℕ) (x : List Bool) :
    (⟨gs ++ hs, out⟩ : Circuit).wires x =
      hs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        ((⟨gs, 0⟩ : Circuit).wires x) := by
  simp [Circuit.wires, List.foldl_append]

private theorem wires_length (gs : List Gate) (out : ℕ) (x : List Bool) :
    ((⟨gs, out⟩ : Circuit).wires x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    simp [Circuit.wires, List.foldl_append] at ih ⊢
    omega

private theorem wires_getD_prefix (gs hs : List Gate) (x : List Bool) (i : ℕ)
    (hi : i < x.length + gs.length) :
    ((⟨gs ++ hs, 0⟩ : Circuit).wires x).getD i false =
      ((⟨gs, 0⟩ : Circuit).wires x).getD i false := by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs g ih =>
    have hlen : i < ((⟨gs ++ hs, 0⟩ : Circuit).wires x).length := by
      rw [wires_length, List.length_append]; omega
    rw [← List.append_assoc, wires_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]
    exact ih

private theorem oneEach_length {r c : ℕ} (u : Fin r) (v : Fin c) :
    (oneEach u v).length = r + c := by
  simp [oneEach]

private theorem oneEach_getD_left {r c : ℕ} (u : Fin r) (v : Fin c) (i : ℕ) (hi : i < r) :
    (oneEach u v).getD i false = decide (u.val = i) := by
  simp [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi, Fin.ext_iff, eq_comm]

private theorem oneEach_getD_right {r c : ℕ} (u : Fin r) (v : Fin c) (j : ℕ) (hj : j < c) :
    (oneEach u v).getD (r + j) false = decide (v.val = j) := by
  simp [oneEach, List.getD_eq_getElem?_getD, hj, Fin.ext_iff, eq_comm]

private theorem list_any_congr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem map_gates_sim (L1 M : ℕ) (ρ : ℕ → ℕ) (gs : List Gate) (x W2 : List Bool)
    (hxlen : x.length = L1)
    (hM : W2.length + gs.length ≤ M)
    (hρ_in : ∀ i < L1, (ρ i < W2.length ∧ W2.getD (ρ i) false = x.getD i false) ∨
                       (M ≤ ρ i ∧ x.getD i false = false))
    (hρ_ge : ∀ i, L1 ≤ i → ρ i = i - L1 + W2.length) :
    ∀ (i : ℕ),
      ((⟨gs.map (fun g => ⟨g.op, g.inputs.map ρ⟩), 0⟩ : Circuit).wires W2).getD (ρ i) false =
        ((⟨gs, 0⟩ : Circuit).wires x).getD i false := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro i
    simp only [List.map_nil, Circuit.wires, List.foldl_nil]
    by_cases hi : i < L1
    · rcases hρ_in i hi with ⟨_, heq⟩ | ⟨hge, hfalse⟩
      · exact heq
      · have : W2.length ≤ ρ i := by simp at hM; omega
        rw [hfalse, List.getD_eq_getElem?_getD, List.getElem?_eq_none this]; rfl
    · have h1 : L1 ≤ i := by omega
      have h2 : W2.length ≤ ρ i := by rw [hρ_ge i h1]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : x.length ≤ i),
        List.getElem?_eq_none h2]
  | append_singleton gs g ih =>
    intro i
    have hM' : W2.length + gs.length ≤ M := by simp at hM; omega
    have ih' := ih hM'
    set gs' : List Gate := gs.map (fun g => ⟨g.op, g.inputs.map ρ⟩)
    set g' : Gate := ⟨g.op, g.inputs.map ρ⟩
    have hmap : (gs ++ [g]).map (fun g => ⟨g.op, g.inputs.map ρ⟩) = gs' ++ [g'] := by
      simp [gs', g']
    rw [hmap, wires_append, wires_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set W1 := (⟨gs, 0⟩ : Circuit).wires x
    set W2' := (⟨gs', 0⟩ : Circuit).wires W2
    have hW1len : W1.length = L1 + gs.length := by rw [wires_length, hxlen]
    have hW2'len : W2'.length = W2.length + gs.length := by
      rw [wires_length]; simp [gs']
    have hval_eq : g'.op.eval (g'.inputs.map fun k => W2'.getD k false) =
        g.op.eval (g.inputs.map fun k => W1.getD k false) := by
      simp only [g', List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      exact ih' k
    rw [hval_eq]
    by_cases hi_lt : i < L1 + gs.length
    · by_cases h1 : i < L1
      · rcases hρ_in i h1 with ⟨hρlt, _⟩ | ⟨hρge, hfalse⟩
        · have hL : ∀ (l : List Bool) (a : Bool) (k : ℕ), k < l.length →
              (l ++ [a]).getD k false = l.getD k false := by
            intro l a k hk
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]
          rw [hL W2' _ (ρ i) (by omega), hL W1 _ i (by omega)]
          exact ih' i
        · have hW2_ge : (W2' ++ [g.op.eval (g.inputs.map fun k => W1.getD k false)]).length ≤ ρ i := by
            simp only [List.length_append, List.length_singleton, hW2'len]
            simp at hM; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hW2_ge]
          simp only [Option.getD_none]
          have hW1_get : (W1 ++ [g.op.eval (g.inputs.map fun k => W1.getD k false)]).getD i false = x.getD i false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < W1.length),
              ← List.getD_eq_getElem?_getD]
            have hpre := wires_getD_prefix [] gs x i (by simpa [hxlen] using h1)
            simpa [W1, Circuit.wires] using hpre
          rw [hW1_get, hfalse]
      · have hρi_lt : ρ i < W2'.length := by rw [hρ_ge i (by omega)]; omega
        have hL : ∀ (l : List Bool) (a : Bool) (k : ℕ), k < l.length →
            (l ++ [a]).getD k false = l.getD k false := by
          intro l a k hk
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]
        rw [hL W2' _ (ρ i) hρi_lt, hL W1 _ i (by omega)]
        exact ih' i
    · by_cases hi_eq : i = L1 + gs.length
      · subst hi_eq
        have hρi_eq : ρ (L1 + gs.length) = W2'.length := by
          rw [hρ_ge _ (by omega)]; omega
        rw [hρi_eq, ← hW1len]
        simp [List.getD_eq_getElem?_getD]
      · have hρi_gt : W2'.length + 1 ≤ ρ i := by
          rw [hρ_ge i (by omega)]; omega
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp [hW1len]; omega : (W1 ++ [_]).length ≤ i),
          List.getElem?_eq_none (by simp [hW2'len]; omega : (W2' ++ [_]).length ≤ ρ i)]


theorem restrict {n m n0 m0 s : Nat} (A : Fin n → Fin m → Bool)
    (fi : Fin n0 → Fin n) (gi : Fin m0 → Fin m) (hfi : Function.Injective fi) (hgi : Function.Injective gi)
    (hc : RepSizeAtMost A s) : RepSizeAtMost (fun u v => A (fi u) (gi v)) s := by
    classical
    obtain ⟨C,hfanC,hsizeC,hrepC⟩ := hc
    let bad := n0 + m0 + C.gates.length
    let σ : ℕ → ℕ := fun i =>
      if h1 : i < n then
        if h2 : ∃ u0 : Fin n0, (fi u0).val = i then (Classical.choose h2).val else bad
      else if h3 : i < n + m then
        if h4 : ∃ v0 : Fin m0, (gi v0).val = i - n then n0 + (Classical.choose h4).val else bad
      else i - (n + m) + (n0 + m0)
    let gs' : List Gate := C.gates.map (fun gt => ⟨gt.op, gt.inputs.map σ⟩)
    refine ⟨(⟨gs', σ C.output⟩ : Circuit), ?_, ?_, ?_⟩
    · intro gt hgt
      simp only [gs', List.mem_map] at hgt
      rcases hgt with ⟨gt0, hgt0, rfl⟩
      have ⟨hop, hlen⟩ := hfanC gt0 hgt0
      exact ⟨hop, by simpa using hlen⟩
    · simp only [Circuit.size, gs', List.length_map]
      exact hsizeC
    · intro u0 v0
      simp only [Circuit.eval]
      have hsim := map_gates_sim (n + m) bad σ C.gates (oneEach (fi u0) (gi v0)) (oneEach u0 v0)
        (oneEach_length (fi u0) (gi v0)) (by rw [oneEach_length])
        (fun i hi => by
          by_cases h1 : i < n
          · by_cases h2 : ∃ u' : Fin n0, (fi u').val = i
            · left
              have hσ : σ i = (Classical.choose h2).val := by simp [σ, h1, h2]
              rw [hσ]
              set u' := Classical.choose h2
              have hu' : (fi u').val = i := Classical.choose_spec h2
              refine ⟨by rw [oneEach_length]; omega, ?_⟩
              rw [oneEach_getD_left u0 v0 u'.val u'.isLt, oneEach_getD_left (fi u0) (gi v0) i h1]
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq]
              constructor
              · intro heq; have h0 : u0 = u' := Fin.ext heq; subst h0; exact hu'
              · intro heq
                have hfi_eq : fi u0 = fi u' := Fin.ext (heq.trans hu'.symm)
                exact congrArg Fin.val (hfi hfi_eq)
            · right
              have hσ : σ i = bad := by simp [σ, h1, h2]
              rw [hσ, oneEach_getD_left (fi u0) (gi v0) i h1]
              refine ⟨le_rfl, ?_⟩
              simp only [decide_eq_false_iff_not]
              intro heq; exact h2 ⟨u0, heq⟩
          · have h3 : i < n + m := hi
            by_cases h4 : ∃ v' : Fin m0, (gi v').val = i - n
            · left
              have hσ : σ i = n0 + (Classical.choose h4).val := by simp [σ, h1, h3, h4]
              rw [hσ]
              set v' := Classical.choose h4
              have hv' : (gi v').val = i - n := Classical.choose_spec h4
              refine ⟨by rw [oneEach_length]; omega, ?_⟩
              have hsub : n + (i - n) = i := by omega
              rw [oneEach_getD_right u0 v0 v'.val v'.isLt, ← hsub,
                  oneEach_getD_right (fi u0) (gi v0) (i - n) (by omega)]
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq]
              constructor
              · intro heq; have h0 : v0 = v' := Fin.ext heq; subst h0; exact hv'
              · intro heq
                have hgi_eq : gi v0 = gi v' := Fin.ext (heq.trans hv'.symm)
                exact congrArg Fin.val (hgi hgi_eq)
            · right
              have hσ : σ i = bad := by simp [σ, h1, h3, h4]
              have hsub : n + (i - n) = i := by omega
              rw [hσ, ← hsub, oneEach_getD_right (fi u0) (gi v0) (i - n) (by omega)]
              refine ⟨le_rfl, ?_⟩
              simp only [decide_eq_false_iff_not]
              intro heq; exact h4 ⟨v0, heq⟩)
        (fun i hi => by
          have h1 : ¬ i < n := by omega
          have h3 : ¬ i < n + m := by omega
          simp [σ, h1, h3, oneEach_length])
      have hres := hsim C.output
      change ((⟨gs', σ C.output⟩ : Circuit).wires (oneEach u0 v0)).getD (σ C.output) false =
        C.eval (oneEach (fi u0) (gi v0)) at hres
      rw [hres, hrepC (fi u0) (gi v0)]

def forward (n w : Nat) := if w<n then w else if w<n+n then w+1 else w+2
end PEqualNP.Outside.L_meta_25454.Frame

namespace PEqualNP.Outside.L_meta_25454.Rank
open PEqualNP.Represents PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Outside.L_meta_25454

theorem enlarge {r c s t : Nat} {A : Fin r → Fin c → Bool} (h : RepSizeAtMost A s) (st : s≤t) :
    RepSizeAtMost A t := by
  obtain ⟨C,mo,le,rep⟩ := h
  exact ⟨C,mo,le.trans st,rep⟩

noncomputable def rank {a b : Nat} (f : Fin a → Fin b) : Nat := Fintype.card (Set.range f)

theorem factor {a b : Nat} (f : Fin a → Fin b) :
    ∃ p : Fin a → Fin (rank f), ∃ q : Fin (rank f) → Fin b,
      Function.Surjective p ∧ Function.Injective q ∧ ∀ i, q (p i)=f i := by
  classical
  let e : (Set.range f) ≃ Fin (rank f) := Fintype.equivFin _
  let p := fun i => e ⟨f i,Set.mem_range_self i⟩
  let q := fun j => (e.symm j).val
  refine ⟨p,q,?_,?_,?_⟩
  · intro j
    obtain ⟨i,hi⟩ := (e.symm j).property
    refine ⟨i,?_⟩
    change e ⟨f i,_⟩ = j
    apply e.symm.injective
    simpa only [Equiv.symm_apply_apply] using (show (⟨f i,Set.mem_range_self i⟩ : Set.range f)=e.symm j from Subtype.ext hi)
  · intro j k h
    apply e.symm.injective
    exact Subtype.ext h
  · intro i
    simp [q,p]

theorem price {r c a b s : Nat} (G : Fin a → Fin b → Bool) (f : Fin r → Fin a) (g : Fin c → Fin b)
    (h : RepSizeAtMost G s) :
    RepSizeAtMost (fun i j => G (f i) (g j)) (s+(r-rank f)+(c-rank g)) := by
  obtain ⟨p,q,ps,qi,pq⟩ := factor f
  obtain ⟨u,v,us,vi,uv⟩ := factor g
  let K := fun i j => G (q i) (v j)
  have small : RepSizeAtMost K s := Frame.restrict G q v qi vi h
  have big := (Fiber.maps r c (rank f) (rank g) s 0 K p u ps us).1 small
  simpa only [K,pq,uv] using big

theorem cardinal_le {a b : Nat} (f : Fin a → Fin b) : rank f ≤ a := by
  obtain ⟨p,_,ps,_,_⟩ := factor f
  simpa using Fintype.card_le_of_surjective p ps

theorem equal_of_rank_le_one {a b : Nat} (f : Fin a → Fin b) (h : rank f ≤ 1) (i j : Fin a) : f i=f j := by
  obtain ⟨p,q,_,_,hp⟩ := factor f
  have h0 := (p i).isLt
  have h1 := (p j).isLt
  have eqn : p i=p j := Fin.ext (by omega)
  rw [←hp i,←hp j,eqn]

theorem idRank (n : Nat) : rank (id : Fin n → Fin n)=n := by
  obtain ⟨p,q,ps,qi,h⟩ := factor (id : Fin n → Fin n)
  have pi : Function.Injective p := by
    intro i j e
    exact ((h i).symm.trans (congrArg q e)).trans (h j)
  have lo := Fintype.card_le_of_injective p pi
  have hi := Fintype.card_le_of_surjective p ps
  simp only [Fintype.card_fin] at lo hi
  omega

theorem transfer {n s : Nat} (hn : 3≤n) (G : Fin n → Fin n → Bool) (f g : Fin n → Fin n)
    (flip : ∀ u v, G (f u) (g v) = !G u v) (orig : Normalize.Checked G s) :
    Normalize.Checked (fun u v => !G u v) (s+2*n-4) := by
  apply Normalize.checked_iff.mpr
  have old := Normalize.checked_iff.mp orig
  have useMap (p q : Fin n → Fin n) (fl : ∀ i j, G (p i) (q j) = !G i j)
      (h : s+(n-rank p)+(n-rank q) ≤ s+2*n-4) : RepSizeAtMost (fun i j => !G i j) (s+2*n-4) := by
    have h' := enlarge (price G p q old) h
    simpa only [fl] using h'
  have rf := cardinal_le f
  have rg := cardinal_le g
  have rpos (p : Fin n → Fin n) : 0<rank p := by
    obtain ⟨a,_,_,_,_⟩ := factor p
    exact Nat.zero_lt_of_lt (a ⟨0,by omega⟩).isLt
  by_cases a : rank f≤1
  · have const (i j v : Fin n) : G i v=G j v := by
      have h1 := flip i v
      have h2 := flip j v
      rw [equal_of_rank_le_one f a i j] at h1
      cases e1 : G i v <;> cases e2 : G j v <;> simp_all
    apply useMap id g (fun u v => (const u (f u) (g v)).trans (flip u v))
    rw [idRank]
    have := rpos g
    omega
  · by_cases b : rank g≤1
    · have const (u i j : Fin n) : G u i=G u j := by
        have h1 := flip u i
        have h2 := flip u j
        rw [equal_of_rank_le_one g b i j] at h1
        cases e1 : G u i <;> cases e2 : G u j <;> simp_all
      apply useMap f id (fun u v => (const (f u) v (g v)).trans (flip u v))
      rw [idRank]
      have := rpos f
      omega
    · exact useMap f g flip (by omega)
end PEqualNP.Outside.L_meta_25454.Rank

namespace PEqualNP.Outside.L_meta_25454.ProfileCore
open PEqualNP.Represents
open PEqualNP.Outside.L_meta_25454
theorem lift {n r c s : ℕ} (f : Fin n → Fin r) (g : Fin n → Fin c)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (nontrivial : 4 ≤ r+c)
    (Q : Fin r → Fin c → Bool)
    (core : Normalize.Checked Q s → Normalize.Checked (fun i j => !Q i j) (s+r+c-4))
    (old : Normalize.Checked (fun i j => Q (f i) (g j)) s) :
    Normalize.Checked (fun i j => !Q (f i) (g j)) (s+2*n-4) := by
  have sm : RepSizeAtMost Q s := (Fiber.maps n n r c 0 s Q f g hf hg).2
    (Normalize.checked_iff.mp old)
  have co := Normalize.checked_iff.mp (core (Normalize.checked_iff.mpr sm))
  have large := (Fiber.maps n n r c (s+r+c-4) 0 (fun i j => !Q i j) f g hf hg).1 co
  have hr : r ≤ n := by simpa using Fintype.card_le_of_surjective f hf
  have hc : c ≤ n := by simpa using Fintype.card_le_of_surjective g hg
  exact Normalize.checked_iff.mpr (Rank.enlarge large (by omega))
end PEqualNP.Outside.L_meta_25454.ProfileCore
namespace PEqualNP.Outside.L_meta_25454.Fiber
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
/-- Append a bank for a list of raw row labels, then one physical AND or OR. -/
theorem rowMask {r c s : ℕ} (H : Fin r → Fin c → Bool) (L : List ℕ)
    (nonempty : L ≠ []) (valid : ∀ a ∈ L, a < r) (b : Bool) (source : RepSizeAtMost H s) :
    RepSizeAtMost (fun u v =>
      if b then H u v || decide (u.val ∈ L) else H u v && decide (u.val ∈ L)) (s+L.length) := by
  obtain ⟨⟨gs,o⟩,hm,hlen,he⟩ := source
  let base := r+c+gs.length
  obtain ⟨bank,port,hbank⟩ : ∃ bank port, orChain base L = (bank,port) := by
    exact ⟨_,_,rfl⟩
  have hh := orChain_spec base L nonempty (fun a ha => by have := valid a ha; dsimp [base];omega)
  rw [hbank] at hh
  obtain ⟨price,law,inside,sem⟩ := hh
  let finish := base+bank.length
  let save := if o < base then o else finish
  let gate : Gate := ⟨if b then .or else .and,[save,port]⟩
  refine ⟨⟨(gs++bank)++[gate],finish⟩,?_,?_,?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hm g h
      · obtain ⟨hop,hg⟩ := law g h
        exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hop,hg⟩
    · obtain rfl := List.mem_singleton.mp h
      cases b <;> simp [gate]
  · change ((gs++bank)++[gate]).length ≤ s+L.length
    change gs.length ≤ s at hlen
    have pos := List.length_pos_iff.mpr nonempty
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    omega
  · intro u v
    let x := oneEach u v
    let w := (⟨gs,0⟩ : Circuit).wires x
    let q := (⟨gs++bank,0⟩ : Circuit).wires x
    have hw : w.length = base := by simp [w,x,base,wires_length,oneEach_length]
    have hq : q.length = finish := by simp [q,x,finish,base,wires_length,oneEach_length,Nat.add_assoc]
    have hsave : q.getD save false = H u v := by
      by_cases good : o<base
      · change ((⟨gs++bank,0⟩ : Circuit).wires x).getD save false = _
        rw [show save=o by simp [save,good],wires_getD_prefix _ _ _ _ (by simpa [x,base,oneEach_length] using good)]
        exact he u v
      · have ho : H u v = false := by
          have e : w.getD o false = H u v := he u v
          rw [List.getD_eq_default _ _ (by omega)] at e
          exact e.symm
        rw [ho,show save=finish by simp [save,good],List.getD_eq_default _ _ (by omega)]
    have eqw : q=(⟨bank,0⟩ : Circuit).wires w := wires_append gs bank 0 x
    have hport : q.getD port false = decide (u.val ∈ L) := by
      rw [eqw,sem w hw]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,decide_eq_true_eq]
      have raw (i : ℕ) (hi : i ∈ L) : w.getD i false = decide (u.val = i) := by
        have hpre := wires_getD_prefix [] gs (oneEach u v) i (by rw [oneEach_length];have := valid i hi;omega)
        change w.getD i false = _
        calc
          _ = (oneEach u v).getD i false := by simpa only [w,x,Circuit.wires,List.foldl_nil,List.nil_append] using hpre
          _ = _ := oneEach_getD_left u v i (valid i hi)
      constructor
      · rintro ⟨a,ha,yes⟩
        rw [raw a ha,decide_eq_true_eq] at yes
        simpa [yes] using ha
      · intro hu
        exact ⟨_,hu,(raw _ hu).trans (by simp)⟩
    change ((⟨(gs++bank)++[gate],finish⟩ : Circuit).wires x).getD finish false = _
    rw [wires_append]
    change (q++[gate.op.eval (gate.inputs.map fun i => q.getD i false)]).getD finish false = _
    have last (vals : List Bool) (x : Bool) : (vals++[x]).getD vals.length false = x := by
      rw [List.getD_eq_getElem?_getD];simp
    rw [←hq,last]
    cases b <;> simp only [gate,Bool.false_eq_true,if_false,if_true,GateOp.eval,List.map_cons,List.map_nil,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,id_eq,Bool.and_true,Bool.or_false,hsave,hport]
end PEqualNP.Outside.L_meta_25454.Fiber
namespace PEqualNP.Outside.L_meta_25454.Stairs
open PEqualNP.Represents
open PEqualNP.Outside.L_meta_25454
def reverse {n : ℕ} (i : Fin n) : Fin n := ⟨n-1-i.val,by omega⟩
theorem reverse_inv {n : ℕ} (i : Fin n) : reverse (reverse i)=i := by
  apply Fin.ext; simp only [reverse]; omega
def shiftLow {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val+1 < n then n-2-i.val else i.val,by split <;> omega⟩
def shiftHigh {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val=0 then 0 else n-i.val,by split <;> omega⟩
theorem low_inv {n : ℕ} (i : Fin n) : shiftLow (shiftLow i)=i := by
  apply Fin.ext; simp only [shiftLow]; split_ifs <;> omega
theorem high_inv {n : ℕ} (i : Fin n) : shiftHigh (shiftHigh i)=i := by
  apply Fin.ext; simp only [shiftHigh]; split_ifs <;> omega

theorem relabel {r c s : ℕ} (G : Fin r → Fin c → Bool)
    (f : Fin r → Fin r) (g : Fin c → Fin c)
    (hf : Function.Involutive f) (hg : Function.Involutive g) (src : RepSizeAtMost G s) :
    RepSizeAtMost (fun i j => G (f i) (g j)) s := by
  simpa using (Fiber.maps r c r c s 0 G f g hf.surjective hg.surjective).1 src

def strict {n : ℕ} (i j : Fin n) := decide (i.val < j.val)
def weak {n : ℕ} (i j : Fin n) := decide (i.val ≤ j.val)

theorem strictComplement {n s : ℕ} (hn : 3 ≤ n) (src : RepSizeAtMost (@strict n) s) :
    RepSizeAtMost (fun i j : Fin n => !strict i j) (s+1) := by
  let G := fun i j : Fin n => strict (shiftLow i) (reverse j)
  have old : RepSizeAtMost G s := relabel strict _ _ low_inv reverse_inv src
  have fresh := Fiber.rowMask G [n-1] (by simp) (by intro a h; simp at h; omega) true old
  have eq : (fun i j => if true then G i j || decide (i.val ∈ [n-1]) else G i j && decide (i.val ∈ [n-1])) =
      (fun i j : Fin n => !strict i j) := by
    funext i j
    by_cases h : i.val+1 < n
    · have ne : i.val≠n-1 := by omega
      have flip : n-2-i.val < n-1-j.val ↔ ¬i.val < j.val := by omega
      simp [G,strict,shiftLow,reverse,h,ne,flip]
      by_cases ij : i < j
      · simp [ij,not_le_of_gt ij]
      · simp [ij,le_of_not_gt ij]
    · have last : i.val=n-1 := by omega
      have ord : ¬i.val < j.val := by omega
      simp [G,strict,shiftLow,reverse,h,last,ord,show ¬n-1 < j.val by omega]
  rw [eq] at fresh
  simpa using fresh

theorem weakComplement {n s : ℕ} (hn : 3 ≤ n) (src : RepSizeAtMost (@weak n) s) :
    RepSizeAtMost (fun i j : Fin n => !weak i j) (s+(n-1)) := by
  let G := fun i j : Fin n => weak (shiftHigh i) (reverse j)
  have old : RepSizeAtMost G s := relabel weak _ _ high_inv reverse_inv src
  let L := (List.range (n-1)).map Nat.succ
  have mem (i : ℕ) : i ∈ L ↔ 0 < i ∧ i < n := by
    simp [L,List.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩; omega
    · intro h; exact ⟨i-1,by omega,by omega⟩
  have hL : L≠[] := by
    have hh := (mem 1).2 (by omega)
    intro h; simp [h] at hh
  have fresh := Fiber.rowMask G L hL (fun i hi => ((mem i).1 hi).2) false old
  have eq : (fun i j => if false then G i j || decide (i.val ∈ L) else G i j && decide (i.val ∈ L)) =
      (fun i j : Fin n => !weak i j) := by
    funext i j
    by_cases h : i.val=0
    · have hnL : i.val∉L := by rw [mem];omega
      simp [G,weak,shiftHigh,reverse,h,hnL,show 0∉L by rw [mem];omega]
    · have hiL : i.val ∈ L := (mem _).2 (by omega)
      have flip : n-i.val ≤ n-1-j.val ↔ ¬i.val ≤ j.val := by omega
      simp [G,weak,shiftHigh,reverse,h,hiL,flip]
      by_cases ij : i ≤ j
      · simp [ij,not_lt_of_ge ij]
      · simp [ij,lt_of_not_ge ij]
  rw [eq] at fresh
  simpa [L] using fresh

def vertical {k : ℕ} (i : Fin (k+1)) (j : Fin k) := decide (j.val < i.val)
def horizontal {k : ℕ} (i : Fin k) (j : Fin (k+1)) := decide (i.val < j.val)
theorem verticalComplement {k s : ℕ} (src : RepSizeAtMost (@vertical k) s) :
    RepSizeAtMost (fun (i : Fin (k+1)) (j : Fin k) => !vertical i j) s := by
  have h := relabel vertical reverse reverse reverse_inv reverse_inv src
  convert h using 1
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp [reverse,vertical]
  omega
theorem horizontalComplement {k s : ℕ} (src : RepSizeAtMost (@horizontal k) s) :
    RepSizeAtMost (fun (i : Fin k) (j : Fin (k+1)) => !horizontal i j) s := by
  have h := relabel horizontal reverse reverse reverse_inv reverse_inv src
  convert h using 1
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp [reverse,horizontal]
  omega
end PEqualNP.Outside.L_meta_25454.Stairs
namespace Dec02.Ferrers
/-- The non-endpoint row thresholds occur because adjacent columns are distinct. -/
theorem affine_cuts {a b : ℕ} (ha : 0 < a) (t : Fin a → ℕ) (upper : ∀ i, t i ≤ b)
    (ordered : StrictMono t)
    (hit : ∀ k, 0 < k → k < b → ∃ i, t i=k) :
    ∃ d : ℕ, d ≤ 1 ∧ (∀ i, t i=d+i.val) ∧ b ≤ d+a ∧ d+a ≤ b+1 := by
  let z : Fin a := ⟨0,ha⟩
  let last : Fin a := ⟨a-1,by omega⟩
  have first : t z ≤ 1 := by
    by_contra! h
    obtain ⟨i,hi⟩ := hit 1 (by omega) (by have := upper z;omega)
    have hzi : z ≤ i := by change 0 ≤ i.val; omega
    have := ordered.monotone hzi
    omega
  have tail : b ≤ t last+1 := by
    by_contra! h
    obtain ⟨i,hi⟩ := hit (t last+1) (by omega) (by omega)
    have hil : i ≤ last := by change i.val ≤ a-1; omega
    have := ordered.monotone hil
    omega
  have next (i j : Fin a) (hij : j.val=i.val+1) : t j=t i+1 := by
    have hlt : i < j := by change i.val < j.val; omega
    have hh := ordered hlt
    by_contra h
    obtain ⟨k,hk⟩ := hit (t i+1) (by omega) (by have := upper j;omega)
    have hik : i < k := ordered.lt_iff_lt.mp (by omega)
    have hkj : k < j := ordered.lt_iff_lt.mp (by omega)
    change i.val < k.val at hik
    change k.val < j.val at hkj
    omega
  have affine (i : Fin a) : t i = t z+i.val := by
    obtain ⟨n,hn⟩ := i
    induction n with
    | zero => simp [z]
    | succ n ih =>
      have hn' : n < a := by omega
      have hh := next ⟨n,hn'⟩ ⟨n+1,hn⟩ rfl
      have hi := ih hn'
      simp only [Fin.val_mk] at hi ⊢
      omega
  refine ⟨t z,first,affine,?_,?_⟩ <;> have hl := affine last <;> have hu := upper last <;> dsimp [last] at * <;> omega
end Dec02.Ferrers
namespace Dec02.Ferrers
def before {a : ℕ} (f : Fin a → ℕ) (i : Fin a) : Finset (Fin a) := Finset.univ.filter (fun j => f j<f i)
def rank {a : ℕ} (f : Fin a → ℕ) (i : Fin a) : Fin a :=
  ⟨(before f i).card,by
    have ss : before f i ⊆ Finset.univ := Finset.subset_univ _
    have neq : before f i ≠ Finset.univ := by
      intro h
      have hh : i∈ before f i := h.symm ▸ Finset.mem_univ i
      simpa [before] using hh
    simpa using Finset.card_lt_card (lt_of_le_of_ne ss neq)⟩
theorem rank_lt {a : ℕ} (f : Fin a → ℕ) {i j : Fin a} (h : f i<f j) : rank f i < rank f j := by
  have sub : before f i ⊆ before f j := by
    intro k hk; simp [before] at hk ⊢; omega
  have neq : before f i ≠ before f j := by
    intro e
    have hi : i ∈ before f j := by simp [before,h]
    rw [←e] at hi
    simpa [before] using hi
  exact Finset.card_lt_card (lt_of_le_of_ne sub neq)
theorem rank_inj {a : ℕ} (f : Fin a → ℕ) (hf : Function.Injective f) : Function.Injective (rank f) := by
  intro i j h
  apply hf
  rcases lt_trichotomy (f i) (f j) with h' | h' | h'
  · have := rank_lt f h'; omega
  · exact h'
  · have := rank_lt f h'; omega
noncomputable def order {a : ℕ} (f : Fin a → ℕ) (hf : Function.Injective f) : Fin a ≃ Fin a :=
  Equiv.ofBijective (rank f) ⟨rank_inj f hf,Finite.surjective_of_injective (rank_inj f hf)⟩
theorem ascending {a : ℕ} (f : Fin a → ℕ) (hf : Function.Injective f) :
    StrictMono (fun k => f ((order f hf).symm k)) := by
  intro i j hh
  let e := order f hf
  have back (x : Fin a) : rank f (e.symm x)=x := e.apply_symm_apply x
  by_contra! h
  rcases lt_or_eq_of_le h with h | h
  · have hm := rank_lt f h
    change rank f (e.symm j)<rank f (e.symm i) at hm
    rw [back,back] at hm
    exact (not_lt_of_ge hh.le) hm
  · have he := hf h
    have eq := congrArg e he
    change e (e.symm j)=e (e.symm i) at eq
    simp at eq
    omega
def row {a b : ℕ} (G : Fin a → Fin b → Bool) (i : Fin a) := Finset.univ.filter (fun j => G i j=true)
def col {a b : ℕ} (G : Fin a → Fin b → Bool) (j : Fin b) := Finset.univ.filter (fun i => G i j=true)
def degree {a b : ℕ} (G : Fin a → Fin b → Bool) (i : Fin a) := (row G i).card
def key {a b : ℕ} (G : Fin a → Fin b → Bool) (j : Fin b) := a-(col G j).card
theorem cards_inj {a b : ℕ} (A : Fin a → Finset (Fin b))
    (chain : ∀ i j, A i⊆A j ∨ A j⊆A i) (sep : Function.Injective A) :
    Function.Injective (fun i => (A i).card) := by
  intro i j h
  change (A i).card = (A j).card at h
  apply sep
  rcases chain i j with ij | ji
  · exact Finset.eq_of_subset_of_card_le ij (by omega)
  · exact (Finset.eq_of_subset_of_card_le ji (by omega)).symm
theorem colchain {a b : ℕ} (G : Fin a → Fin b → Bool) (chain : ∀ i k, row G i⊆row G k ∨ row G k⊆row G i) :
    ∀ j k, col G j⊆col G k ∨ col G k⊆col G j := by
  intro j k
  by_contra! h
  obtain ⟨u,huj,huk⟩ := Finset.not_subset.mp h.1
  obtain ⟨v,hvk,hvj⟩ := Finset.not_subset.mp h.2
  simp only [col,Finset.mem_filter,Finset.mem_univ,true_and] at huj huk hvk hvj
  rcases chain u v with uv | vu
  · exact hvj (by have := uv (by simpa [row] using huj : j∈row G u); simpa [row] using this)
  · exact huk (by have := vu (by simpa [row] using hvk : k∈row G v); simpa [row] using this)
theorem threshold_bit {a b : ℕ} (G : Fin a → Fin b → Bool)
    (chain : ∀ j k, col G j⊆col G k ∨ col G k⊆col G j) (i : Fin a) (j : Fin b) :
    G i j = decide ((rank (key G) j).val<degree G i) := by
  have bound (k : Fin b) : (col G k).card≤a := by simpa using (col G k).card_le_univ
  have cmp (k : Fin b) : key G k < key G j ↔ (col G j).card < (col G k).card := by
    have := bound k; have := bound j; unfold key; omega
  by_cases yes : G i j=true
  · have sub : before (key G) j ⊆ row G i := by
      intro k hk
      have less := (cmp k).1 (by simpa [before] using hk)
      rcases chain j k with jk | kj
      · have := jk (by simpa [col] using yes : i∈col G j)
        simpa [row,col] using this
      · have := Finset.card_le_card kj;omega
    have neq : before (key G) j ≠ row G i := by
      intro e
      have hj : j∈row G i := by simpa [row] using yes
      rw [←e] at hj
      simpa [before] using hj
    have hh := Finset.card_lt_card (lt_of_le_of_ne sub neq)
    rw [yes]
    exact (decide_eq_true hh).symm
  · have sub : row G i ⊆ before (key G) j := by
      intro k hk
      have hk' : i∈col G k := by simpa [row,col] using hk
      have hj' : i∉col G j := by simpa [col] using yes
      have nkj : ¬col G k⊆col G j := fun kj => hj' (kj hk')
      have jk := (chain j k).resolve_right nkj
      have less := Finset.card_lt_card (lt_of_le_of_ne jk (fun e => nkj (by rw [e])))
      simpa [before] using (cmp k).2 less
    have hh := Finset.card_le_card sub
    simp [Bool.eq_false_iff.mpr yes,rank,degree,not_lt_of_ge hh]
theorem interior_hits {a b : ℕ} (t : Fin a → ℕ)
    (distinct : Function.Injective (fun j : Fin b => fun i : Fin a => decide (j.val < t i))) :
    ∀ k, 0 < k → k < b → ∃ i, t i=k := by
  intro k hk hk'
  by_contra! hn
  let p : Fin b := ⟨k-1,by omega⟩
  let q : Fin b := ⟨k,hk'⟩
  have h : p=q := distinct (by
    funext i
    apply decide_eq_decide.mpr
    change (k-1 < t i ↔ k < t i)
    have := hn i
    omega)
  have := congrArg Fin.val h
  dsimp [p,q] at this
  omega
theorem sortedModel {a b : ℕ} (G : Fin a → Fin b → Bool)
    (chain : ∀ i j, row G i ⊆ row G j ∨ row G j ⊆ row G i)
    (rsep : Function.Injective (row G)) (csep : Function.Injective (col G)) :
    ∃ (e : Fin a ≃ Fin a) (f : Fin b ≃ Fin b) (t : Fin a → ℕ),
      StrictMono t ∧ (∀ i, t i ≤ b) ∧ (∀ k, 0 < k → k < b → ∃ i, t i=k) ∧
        ∀ i j, G i j = decide ((f j).val < t (e i)) := by
  have cc := colchain G chain
  have ri : Function.Injective (degree G) := cards_inj (row G) chain rsep
  have ci : Function.Injective (key G) := by
    intro x y he
    apply cards_inj (col G) cc csep
    have hx : (col G x).card ≤ a := by simpa using (col G x).card_le_univ
    have hy : (col G y).card ≤ a := by simpa using (col G y).card_le_univ
    change a-(col G x).card=a-(col G y).card at he
    change (col G x).card=(col G y).card
    omega
  let e := order (degree G) ri
  let f := order (key G) ci
  let t (i : Fin a) := degree G (e.symm i)
  have repr (i : Fin a) (j : Fin b) : G i j = decide ((f j).val < t (e i)) := by
    have lab : f j=rank (key G) j := rfl
    simp only [lab,t,Equiv.symm_apply_apply]
    exact threshold_bit G cc i j
  refine ⟨e,f,t,ascending _ ri,fun i => ?_,interior_hits t ?_,repr⟩
  · change (row G (e.symm i)).card ≤ b
    simpa using (row G (e.symm i)).card_le_univ
  · intro j k eq
    apply f.symm.injective
    apply csep
    ext i
    simp only [col,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [repr,repr]
    simp only [Equiv.apply_symm_apply]
    have he := congrFun eq (e i)
    change decide (j.val < t (e i)) = decide (k.val < t (e i)) at he
    rw [he]
end Dec02.Ferrers
namespace Dec02.Ferrers.Low
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.L_meta_25454
theorem pos2 {G : Fin 2 → Fin 2 → Bool} {s : ℕ}
    (separate : ∀ o : Fin 5, ∃ i j, (oneEach i j).getD o.val false ≠ G i j)
    (src : RepSizeAtMost G s) : 1 ≤ s := by
  by_contra! h
  obtain ⟨⟨gs,o⟩,hm,hl,hr⟩ := src
  change gs.length ≤ s at hl
  have he : gs=[] := List.length_eq_zero_iff.mp (by omega)
  subst gs
  let k : Fin 5 := ⟨min o 4,by omega⟩
  obtain ⟨i,j,hij⟩ := separate k
  apply hij
  have ev : (oneEach i j).getD o false=G i j := hr i j
  by_cases small : o≤4
  · simpa only [k,min_eq_left small] using ev
  · have length : (oneEach i j).length=4 := by simp [oneEach]
    change (oneEach i j).getD (min o 4) false=_
    rw [min_eq_right (by omega),List.getD_eq_default _ _ (by omega)]
    rw [List.getD_eq_default _ _ (by omega)] at ev
    exact ev
theorem square2 (d : ℕ) (hd : d≤1) (s : ℕ) (src : RepSizeAtMost
    (fun i j : Fin 2 => decide (j.val < d+i.val)) s) :
    RepSizeAtMost (fun i j : Fin 2 => !decide (j.val < d+i.val)) s := by
  interval_cases d
  · have hp := pos2 (G:=fun i j : Fin 2 => decide (j.val < 0+i.val)) (by decide +kernel) src
    let C : Circuit := ⟨[⟨.or,[0,3]⟩],4⟩
    exact ⟨C,by simp [C,Monotone2],hp,by decide +kernel⟩
  · have hp := pos2 (G:=fun i j : Fin 2 => decide (j.val < 1+i.val)) (by decide +kernel) src
    let C : Circuit := ⟨[⟨.and,[0,3]⟩],4⟩
    exact ⟨C,by simp [C,Monotone2],hp,by decide +kernel⟩

theorem constant {n : ℕ} (b : Bool) : RepSizeAtMost (fun (_ _ : Fin n) => b) 1 := by
  let C : Circuit := ⟨[⟨if b then .and else .or,[]⟩],n+n⟩
  refine ⟨C,by cases b <;> simp [C,Monotone2],by rfl,?_⟩
  intro i j
  have h : (oneEach i j).length=n+n := by simp [oneEach]
  cases b <;> change ((oneEach i j)++[_]).getD (n+n) false = _ <;> rw [←h,List.getD_eq_getElem?_getD] <;> simp [GateOp.eval]
theorem onlyShore {n s : ℕ} (hn : 3≤n) (G : Fin n → Fin n → Bool)
    (shore : (∀ i k j,G i j=G k j) ∨ (∀ i j k,G i j=G i k))
    (src : Normalize.Checked G s) : Normalize.Checked (fun i j=> !G i j) (s+2*n-4) := by
  classical
  by_cases no : ∀ i j,G i j=false
  · have := Rank.enlarge (constant (n:=n) true) (by omega : 1≤s+2*n-4)
    apply Normalize.checked_iff.mpr
    simpa only [no,Bool.not_false] using this
  by_cases yes : ∀ i j,G i j=true
  · have := Rank.enlarge (constant (n:=n) false) (by omega : 1≤s+2*n-4)
    apply Normalize.checked_iff.mpr
    simpa only [yes,Bool.not_true] using this
  push_neg at no yes
  obtain ⟨r,c,hR⟩ := no
  obtain ⟨x,y,hX⟩ := yes
  have ht : G r c=true := by cases h:G r c <;> simp_all
  have hf : G x y=false := by cases h:G x y <;> simp_all
  rcases shore with rowEq|colEq
  · apply Rank.transfer hn G id (fun j => if G r j then y else c) _ src
    intro i j
    rw [rowEq i r j]
    change G i (if G r j then y else c) = !G r j
    cases h : G r j
    · simpa [h,rowEq i r c] using ht
    · simpa [h,rowEq i x y] using hf
  · apply Rank.transfer hn G (fun i => if G i c then x else r) id _ src
    intro i j
    rw [colEq i j c]
    change G (if G i c then x else r) j = !G i c
    cases h : G i c
    · simpa [h,colEq r j c] using ht
    · simpa [h,colEq x j y] using hf
end Dec02.Ferrers.Low
namespace Dec02.Ferrers
open PEqualNP.Represents
open PEqualNP.Outside.L_meta_25454
open PEqualNP.Outside.L_meta_25454.Stairs
def Covers {a b : ℕ} (Q : Fin a → Fin b → Bool) := ∀ s, RepSizeAtMost Q s →
  RepSizeAtMost (fun i j => !Q i j) (s+a+b-4)
theorem permCovers {a b : ℕ} {Q : Fin a → Fin b → Bool} (qc : Covers Q)
    (e : Fin a ≃ Fin a) (f : Fin b ≃ Fin b) (G : Fin a → Fin b → Bool)
    (hg : ∀ i j,G i j=Q (e i) (f j)) : Covers G := by
  intro s src
  have eq : G=fun i j=>Q (e i) (f j) := by funext i j; exact hg i j
  subst G
  have orig := (Fiber.maps a b a b 0 s Q e f e.surjective f.surjective).2 src
  simpa only [Nat.sub_self,Nat.add_zero] using
    (Fiber.maps a b a b (s+a+b-4) 0 (fun i j=> !Q i j) e f e.surjective f.surjective).1 (qc s orig)
def revE (n : ℕ) : Fin n ≃ Fin n := ⟨reverse,reverse,reverse_inv,reverse_inv⟩
theorem affineCore {a b d : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (d1 : d ≤ 1) (lo : b ≤ d+a) (hi : d+a ≤ b+1) :
    Covers (fun (i : Fin a) (j : Fin b) => decide (j.val < d+i.val)) := by
  by_cases same : a=b
  · subst b
    by_cases small : a=2
    · subst a
      intro s src
      have h := Low.square2 d d1 s src
      exact Rank.enlarge h (by omega)
    have big : 3≤a := by omega
    have choices : d=0 ∨ d=1 := by omega
    rcases choices with rfl | rfl
    · have qc : Covers (@strict a) := fun s src => Rank.enlarge (strictComplement big src) (by omega)
      apply permCovers qc (revE a) (revE a)
      intro i j
      apply decide_eq_decide.mpr
      change j.val < 0+i.val ↔ a-1-i.val < a-1-j.val
      omega
    · have qc : Covers (@weak a) := fun s src => Rank.enlarge (weakComplement big src) (by omega)
      apply permCovers qc (revE a) (revE a)
      intro i j
      apply decide_eq_decide.mpr
      change j.val < 1+i.val ↔ a-1-i.val ≤ a-1-j.val
      omega
  · intro s src
    let Q := fun (i : Fin a) (j : Fin b) => decide (j.val < d+i.val)
    have h := Stairs.relabel Q reverse reverse reverse_inv reverse_inv src
    have eq : (fun i j => Q (reverse i) (reverse j))=(fun i j => !Q i j) := by
      funext i j
      change decide (b-1-j.val < d+(a-1-i.val)) = !decide (j.val<d+i.val)
      have flipEq : (b-1-j.val < d+(a-1-i.val)) ↔ ¬ j.val < d+i.val := by omega
      by_cases h : j.val < d+i.val
      · simp [h,show ¬(b-1-j.val < d+(a-1-i.val)) from fun p => (flipEq.mp p) h]
      · simp [h,flipEq.mpr h]
    rw [eq] at h
    exact Rank.enlarge h (by omega)
theorem distinctFerrers {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (G : Fin a → Fin b → Bool)
    (chain : ∀ i j, row G i ⊆ row G j ∨ row G j ⊆ row G i)
    (rsep : Function.Injective (row G)) (csep : Function.Injective (col G)) : Covers G := by
  obtain ⟨e,f,t,mono,upper,hit,hG⟩ := sortedModel G chain rsep csep
  obtain ⟨d,h1,aff,hlo,hhi⟩ := affine_cuts (by omega) t upper mono hit
  apply permCovers (affineCore ha hb h1 hlo hhi) e f
  intro i j
  simpa only [aff] using hG i j
theorem checkedFerrers {n a b s : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (G : Fin a → Fin b → Bool)
    (chain : ∀ i j, row G i ⊆ row G j ∨ row G j ⊆ row G i)
    (rsep : Function.Injective (row G)) (csep : Function.Injective (col G))
    (p : Fin n → Fin a) (q : Fin n → Fin b) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (src : Normalize.Checked (fun i j => G (p i) (q j)) s) :
    Normalize.Checked (fun i j => !G (p i) (q j)) (s+2*n-4) :=
  ProfileCore.lift p q hp hq (by omega) G
    (fun h => Normalize.checked_iff.mpr (distinctFerrers ha hb G chain rsep csep s (Normalize.checked_iff.mp h))) src
end Dec02.Ferrers
namespace Dec02.Ferrers
open PEqualNP.Outside.L_meta_25454
noncomputable section
/-- Number and label the realized profiles; equality of labels is exactly equality of values. -/
theorem classes {r : ℕ} {α : Type} [DecidableEq α] (v : Fin r → α) :
    ∃ (a : ℕ) (f : Fin r → Fin a), a=(Finset.univ.image v).card ∧
      Function.Surjective f ∧ ∀ x y, f x=f y ↔ v x=v y := by
  let S := Finset.univ.image v
  let e := Fintype.equivFin (↥S)
  let code (i : Fin r) : ↥S := ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ _)⟩
  refine ⟨Fintype.card (↥S),fun i => e (code i),by simp [S],?_,?_⟩
  · intro j
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (e.symm j).property
    refine ⟨i,?_⟩
    change e (code i)=j
    rw [show code i=e.symm j from Subtype.ext hi,e.apply_symm_apply]
  · intro i j
    constructor
    · intro h; exact congrArg Subtype.val (e.injective h)
    · intro h; exact congrArg e (Subtype.ext h)

theorem directFerrers {n s : ℕ} (H : Fin n → Fin n → Bool)
    (chain : ∀ i j, row H i ⊆ row H j ∨ row H j ⊆ row H i)
    (rge : 2 ≤ (Finset.univ.image (row H)).card) (cge : 2 ≤ (Finset.univ.image (col H)).card)
    (src : Normalize.Checked H s) :
    Normalize.Checked (fun i j => !H i j) (s+2*n-4) := by
  classical
  obtain ⟨a,p,ha,hp,pr⟩ := classes (row H)
  obtain ⟨b,q,hb,hq,qr⟩ := classes (col H)
  let u := Function.surjInv hp
  let v := Function.surjInv hq
  have up (i : Fin a) : p (u i)=i := Function.rightInverse_surjInv hp i
  have vq (j : Fin b) : q (v j)=j := Function.rightInverse_surjInv hq j
  let G (i : Fin a) (j : Fin b) := H (u i) (v j)
  have rows (i k : Fin n) (eq : p i=p k) (j : Fin n) : H i j=H k j := by
    apply Bool.eq_iff_iff.mpr
    have ee := (pr _ _).1 eq
    simpa [row] using (show j∈row H i ↔ j∈row H k by rw [ee])
  have cols (i : Fin n) (j k : Fin n) (eq : q j=q k) : H i j=H i k := by
    apply Bool.eq_iff_iff.mpr
    have ee := (qr _ _).1 eq
    simpa [col] using (show i∈col H j ↔ i∈col H k by rw [ee])
  have re (i j : Fin n) : G (p i) (q j)=H i j :=
    (rows _ _ (up (p i)) _).trans (cols i _ _ (vq (q j)))
  have split (i k : Fin a) (h : row H (u i) ⊆ row H (u k)) : row G i ⊆ row G k := by
    intro j hj
    have hj' : v j∈row H (u i) := by simpa [row,G] using hj
    simpa [row,G] using h hj'
  have ch (i k : Fin a) : row G i ⊆ row G k ∨ row G k ⊆ row G i :=
    (chain (u i) (u k)).imp (split i k) (split k i)
  have distR : Function.Injective (row G) := by
    intro i k eq
    rw [←up i,←up k]
    apply (pr _ _).2
    ext j
    have h : q j∈row G i ↔ q j∈row G k := by rw [eq]
    simp only [row,Finset.mem_filter,Finset.mem_univ,true_and,G] at h ⊢
    rw [cols (u i) _ _ (vq (q j)),cols (u k) _ _ (vq (q j))] at h
    exact h
  have distC : Function.Injective (col G) := by
    intro i k eq
    rw [←vq i,←vq k]
    apply (qr _ _).2
    ext j
    have h : p j∈col G i ↔ p j∈col G k := by rw [eq]
    simp only [col,Finset.mem_filter,Finset.mem_univ,true_and,G] at h ⊢
    rw [rows _ _ (up (p j)),rows _ _ (up (p j))] at h
    exact h
  have heq : (fun i j => G (p i) (q j))=H := by funext i j;exact re i j
  have res := checkedFerrers (by omega : 2≤a) (by omega : 2≤b) G ch distR distC p q hp hq (heq.symm ▸ src)
  have ee : (fun i j => !G (p i) (q j))=(fun i j => !H i j) := by funext i j;rw [re]
  rw [ee] at res
  exact res
end
end Dec02.Ferrers
namespace Dec02.Ferrers
open PEqualNP.Outside.L_meta_25454
theorem allFerrers {n s : ℕ} (hn : 3≤n) (H : Fin n → Fin n → Bool)
    (chain : ∀ i j, row H i ⊆ row H j ∨ row H j ⊆ row H i) (src : Normalize.Checked H s) :
    Normalize.Checked (fun i j => !H i j) (s+2*n-4) := by
  classical
  by_cases hr : 2 ≤ (Finset.univ.image (row H)).card
  · by_cases hc : 2 ≤ (Finset.univ.image (col H)).card
    · exact directFerrers H chain hr hc src
    · obtain ⟨b,p,hb,_,h⟩ := classes (col H)
      apply Low.onlyShore hn H (Or.inr ?_) src
      intro i j k
      have eq : p j=p k := Fin.ext (by have := (p j).isLt; have := (p k).isLt;omega)
      have ee := (h j k).1 eq
      apply Bool.eq_iff_iff.mpr
      simpa [col] using (show i∈col H j ↔ i∈col H k by rw [ee])
  · obtain ⟨a,p,ha,_,h⟩ := classes (row H)
    apply Low.onlyShore hn H (Or.inl ?_) src
    intro i k j
    have eq : p i=p k := Fin.ext (by have := (p i).isLt; have := (p k).isLt;omega)
    have ee := (h i k).1 eq
    apply Bool.eq_iff_iff.mpr
    simpa [row] using (show j∈row H i ↔ j∈row H k by rw [ee])
end Dec02.Ferrers
