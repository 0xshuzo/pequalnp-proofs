import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_19384.Frame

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
def lifted (n : Nat) (C : Circuit) : Circuit :=
  ⟨C.gates.map (fun g => ⟨g.op,g.inputs.map (forward n)⟩),forward n C.output⟩
theorem lifted_agree {n : Nat} (C : Circuit) (u v : Fin n) :
    (lifted n C).eval (oneEach u.castSucc v.castSucc)=C.eval (oneEach u v) := by
  have hh := map_gates_sim (n+n) ((n+1)+(n+1)+C.gates.length) (forward n) C.gates
     (oneEach u v) (oneEach u.castSucc v.castSucc) (oneEach_length _ _) (by rw [oneEach_length])
     (fun w hw => by
       left
       by_cases h : w<n
       · rw [show forward n w=w by simp [forward,h]]
         exact ⟨by rw [oneEach_length]; omega,by rw [oneEach_getD_left _ _ w (by omega),oneEach_getD_left _ _ w h]; rfl⟩
       · rw [show forward n w=w+1 by simp [forward,h,hw]]
         refine ⟨by rw [oneEach_length]; omega,?_⟩
         have ew : w=n+(w-n) := by omega
         have ew' : w+1=n+1+(w-n) := by omega
         have h1:= oneEach_getD_right u.castSucc v.castSucc (w-n) (by omega)
         have h2:= oneEach_getD_right u v (w-n) (by omega)
         rw [ew',h1]; simpa only [← ew] using h2.symm)
     (fun w hw => by rw [oneEach_length]; simp [forward,show ¬w<n by omega,show ¬w<n+n by omega]; omega)
  exact hh C.output
def outer (n : Nat) (C : Circuit) : Circuit :=
  let D := lifted n C
  let fresh := (n+1)+(n+1)+D.gates.length
  ⟨D.gates ++ [⟨.or,[D.output,n]⟩,⟨.or,[fresh,(n+1)+n]⟩],fresh+1⟩
theorem outer_eval (n : Nat) (C : Circuit) (u v : Fin (n+1)) :
  (outer n C).eval (oneEach u v)=
    (((lifted n C).eval (oneEach u v) || decide (u.val=n)) || decide (v.val=n)) := by
  let D := lifted n C
  let W := D.wires (oneEach u v)
  have hw : W.length=(n+1)+(n+1)+D.gates.length := by
    exact (wires_length D.gates D.output _).trans (by rw [oneEach_length])
  have hleft : W.getD n false=decide (u.val=n) := by
    have H := wires_getD_prefix [] D.gates (oneEach u v) n (by rw [oneEach_length]; simp <;> omega)
    exact H.trans (oneEach_getD_left u v n (by omega))
  have hright : W.getD (n+1+n) false=decide (v.val=n) := by
    have H := wires_getD_prefix [] D.gates (oneEach u v) (n+1+n) (by rw [oneEach_length]; simp <;> omega)
    exact H.trans (oneEach_getD_right u v n (by omega))
  let a := GateOp.or.eval [W.getD D.output false,W.getD n false]
  have hor (x y : Bool) : GateOp.or.eval [x,y]=(x||y) := by cases x <;> cases y <;> rfl
  have hw1 : (W++[a]).getD (n+1+n) false=W.getD (n+1+n) false :=
    List.getD_append _ _ _ _ (by omega)
  have hw2 : (W++[a]).getD ((n+1)+(n+1)+D.gates.length) false=a := by
    rw [← hw];simp [List.getD_eq_getElem?_getD]
  let b := GateOp.or.eval [(W++[a]).getD ((n+1)+(n+1)+D.gates.length) false,(W++[a]).getD (n+1+n) false]
  have spec : (outer n C).eval (oneEach u v)=b := by
    unfold Circuit.eval outer
    rw [wires_append]
    change (((W++[a])++[b]).getD ((n+1)+(n+1)+D.gates.length+1) false)=b
    rw [← hw];simp [List.getD_eq_getElem?_getD]
  change (outer n C).eval (oneEach u v)=((W.getD D.output false||decide (u.val=n))||decide (v.val=n))
  rw [spec]
  change GateOp.or.eval [(W++[a]).getD ((n+1)+(n+1)+D.gates.length) false,(W++[a]).getD (n+1+n) false] = _
  rw [hw2,hw1,hright,hor]
  change (GateOp.or.eval [W.getD D.output false,W.getD n false] || _) = _
  rw [hleft,hor]
theorem outer_mono {n : Nat} {C : Circuit} (hm : Monotone2 C) : Monotone2 (outer n C) := by
  intro g hg
  simp only [outer,lifted,List.mem_append,List.mem_cons,List.mem_singleton,List.mem_map,List.not_mem_nil,or_false] at hg
  rcases hg with ⟨y,hy,rfl⟩|rfl|rfl
  · have H := hm y hy
    exact ⟨H.1,by simpa using H.2⟩
  · simp
  · simp
theorem borderStep {n : Nat} (hn : 3≤n) (A : Fin (n+1) → Fin (n+1) → Bool)
    (hrow : ∀ j, A (Fin.last n) j=true) (hcol : ∀ i, A i (Fin.last n)=true)
    (hsmall : ∀ s, RepSizeAtMost (fun i j : Fin n => !A i.castSucc j.castSucc) s →
      RepSizeAtMost (fun i j : Fin n => A i.castSucc j.castSucc) (s+(2*n-4))) :
    ∀ s, RepSizeAtMost (fun i j => !A i j) s → RepSizeAtMost A (s+(2*(n+1)-4)) := by
  intro s hs
  have hlow := restrict (fun i j => !A i j) Fin.castSucc Fin.castSucc
    (fun _ _ h => Fin.ext (congrArg (fun a : Fin (n+1) => a.val) h)) (fun _ _ h => Fin.ext (congrArg (fun a : Fin (n+1) => a.val) h)) hs
  obtain ⟨C,hm,hc,ha⟩ := hsmall s hlow
  refine ⟨outer n C,outer_mono hm,?_,?_⟩
  · simp only [outer,lifted,Circuit.size,List.length_append,List.length_map,List.length_cons,List.length_nil] at hc ⊢
    omega
  · intro u v
    rw [outer_eval]
    by_cases hu : u.val=n
    · have he : u=Fin.last n := Fin.ext hu
      rw [he,hrow];simp
    by_cases hv : v.val=n
    · have he : v=Fin.last n := Fin.ext hv
      rw [he,hcol];simp
    have u0 : u.val<n := by have:=u.isLt; omega
    have v0 : v.val<n := by have:=v.isLt; omega
    simp only [hu,hv,decide_false,Bool.or_false]
    exact (lifted_agree C ⟨u.val,u0⟩ ⟨v.val,v0⟩).trans (ha ⟨u.val,u0⟩ ⟨v.val,v0⟩)
end PEqualNP.Outside.L_meta_19384.Frame
