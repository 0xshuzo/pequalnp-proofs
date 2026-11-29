import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19158.Splice
open PEqualNP.CircuitLowerBounds PEqualNP.Represents PEqualNP.MetaComplexity
-- Physical wire transport and OR-chain construction from L_meta_25464.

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

def bank (gs : List Gate) (x : List Bool) := (⟨gs,0⟩ : Circuit).wires x
def active (g : Gate) (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
def renamed (ρ : Nat → Nat) (g : Gate) : Gate := ⟨g.op,g.inputs.map ρ⟩
def routing (l m out i : Nat) : Nat := if i<l then i else if i=l then out else i-(l+1)+m

theorem surgery {α : Type} (N : Nat) (x : α → List Bool) (hx : ∀ a,(x a).length=N)
    (pre post extra : List Gate) (g : Gate) (o t : Nat)
    (ht : t<N+pre.length+extra.length)
    (agree : ∀ a, (bank extra (bank pre (x a))).getD t false = active g (bank pre (x a))) :
    let ρ := routing (N+pre.length) (N+pre.length+extra.length) t
    let D : Circuit := ⟨(pre++extra)++post.map (renamed ρ),ρ o⟩
    ∀ a, D.eval (x a) = (⟨(pre++[g])++post,o⟩ : Circuit).eval (x a) := by
  dsimp only
  intro a
  let l:=N+pre.length
  let m:=l+extra.length
  let ρ:=routing l m t
  let W:=bank pre (x a)
  let U:=W++[active g W]
  let V:=bank extra W
  have wl : W.length=l := by simpa [W,bank,l,hx] using wires_length pre 0 (x a)
  have ul : U.length=l+1 := by simp [U,wl]
  have vl : V.length=m := by simpa [V,bank,m,wl] using wires_length extra 0 W
  have earlier (i : Nat) (h : i<l+1) :
      (ρ i<V.length ∧ V.getD (ρ i) false=U.getD i false) ∨
      (m+post.length≤ρ i ∧ U.getD i false=false) := by
    left
    by_cases hi : i<l
    · have rt : ρ i=i := by simp [ρ,routing,hi]
      rw [rt]; refine ⟨by rw [vl]; dsimp [m]; omega,?_⟩
      have ip : i<W.length := by omega
      have unchanged := wires_getD_prefix [] extra W i (by simpa using ip)
      have hu : U.getD i false = W.getD i false := List.getD_append _ _ _ _ ip
      rw [hu]
      simpa [V,bank,Circuit.wires] using unchanged
    · have h' : i=l := by omega
      subst i
      have route : ρ l=t := by simp [ρ,routing]
      rw [route]; refine ⟨by simpa [vl,m,l] using ht,?_⟩
      have hU : U.getD l false = active g W := by change (W++[_]).getD l false = _; rw [← wl]; simp
      rw [hU]; exact agree a
  have later (i : Nat) (h : l + 1 ≤ i) : ρ i = i-(l+1)+V.length := by
    simp [ρ,routing,show ¬i<l by omega,show i≠l by omega,vl]
  have ok:=map_gates_sim (l+1) (m+post.length) ρ post U V ul (by omega) earlier later o
  have bank_new : bank (pre++extra) (x a) = V := by
    exact wires_append pre extra 0 (x a)
  have bank_old : bank (pre++[g]) (x a) = U := by
    exact wires_append pre [g] 0 (x a)
  change (bank ((pre++extra)++post.map (renamed ρ)) (x a)).getD (ρ o) false =
    (bank ((pre++[g])++post) (x a)).getD o false
  have append (p q : List Gate) : bank (p++q) (x a) = bank q (bank p (x a)) := wires_append p q 0 (x a)
  rw [append (pre++extra),append (pre++[g]),bank_new,bank_old]
  exact ok

def Legal (gs : List Gate) : Prop :=
  ∀ g ∈ gs, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2

theorem anyCircuit (base : Nat) (L : List Nat) (ports : ∀ j ∈ L, j<base) :
    ∃ (extra : List Gate) (t : Nat), Legal extra ∧ t<base+extra.length ∧
      extra.length≤max 1 (L.length-1) ∧
      ∀ W : List Bool, W.length=base → (bank extra W).getD t false=L.any (fun i => W.getD i false) := by
  by_cases ne : L=[]
  · subst L
    refine ⟨[⟨.or,[]⟩],base,?_,by simp,by decide,?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst g
      simp
    · intro W h
      subst base
      simp [bank,Circuit.wires,GateOp.eval]
  · obtain ⟨extra,t,ht⟩ := (show ∃ (extra : List Gate) (t : Nat), orChain base L=(extra,t) from
        ⟨(orChain base L).1,(orChain base L).2,rfl⟩)
    have spec:=orChain_spec base L ne ports
    rw [ht] at spec
    obtain ⟨cost,legal,hout,eval⟩:=spec
    exact ⟨extra,t,legal,hout,by omega,eval⟩

theorem replaceCovered {n s : Nat} (hn : 3≤n) (A : Fin n → Fin n → Bool)
    (pre post : List Gate) (g : Gate) (out : Nat)
    (pp : Legal pre) (qq : Legal post)
    (rep : Represents A (⟨(pre++[g])++post,out⟩ : Circuit))
    (sz : pre.length + 1 + post.length ≤ s)
    (L : List Nat) (ports : ∀ i ∈ L, i< n+n+pre.length) (len : L.length≤2*n-3)
    (cover : ∀ u v : Fin n, active g (bank pre (oneEach u v)) =
      L.any (fun i => (bank pre (oneEach u v)).getD i false)) :
    RepSizeAtMost A (s+(2*n-5)) := by
  obtain ⟨extra,t,good,ht,he,heval⟩ := anyCircuit (n+n+pre.length) L ports
  let ρ := routing (n+n+pre.length) (n+n+pre.length+extra.length) t
  let D : Circuit := ⟨(pre++extra)++post.map (renamed ρ),ρ out⟩
  have trans := surgery (n+n) (fun p : Fin n × Fin n => oneEach p.1 p.2)
    (fun p => oneEach_length _ _) pre post extra g out t ht (by
      intro p
      rw [heval _ (by simp [bank,wires_length,oneEach_length]),← cover p.1 p.2])
  refine ⟨D,?_,?_,?_⟩
  · intro y hy
    change y ∈ (pre++extra)++post.map (renamed ρ) at hy
    rcases List.mem_append.mp hy with hx|hx
    · rcases List.mem_append.mp hx with hp|hr
      · exact pp y hp
      · exact good y hr
    · obtain ⟨z,hz,rfl⟩:= List.mem_map.mp hx
      have Z:=qq z hz
      simpa [renamed] using Z
  · change ((pre++extra)++post.map (renamed ρ)).length ≤ _
    simp only [List.length_append,List.length_map]
    omega
  · intro u v
    exact (trans (u,v)).trans (rep u v)

theorem stable_raw {n : Nat} (pre : List Gate) (u v : Fin n) (i : Nat) (h : i<n+n) :
    (bank pre (oneEach u v)).getD i false=(oneEach u v).getD i false := by
  have h' := wires_getD_prefix [] pre (oneEach u v) i (by simpa [oneEach_length] using h)
  simpa [bank,Circuit.wires] using h'

theorem rawCover {n s : Nat} (hn : 3≤n) (A : Fin n → Fin n → Bool)
    (pre post : List Gate) (g : Gate) (out : Nat)
    (pp : Legal pre) (qq : Legal post)
    (rep : Represents A (⟨(pre++[g])++post,out⟩ : Circuit))
    (sz : pre.length + 1 + post.length ≤ s)
    (L : List Nat) (ports : ∀ i ∈ L, i<n+n) (len : L.length≤2*n-3)
    (cover : ∀ u v : Fin n, active g (bank pre (oneEach u v)) =
      L.any (fun i => (oneEach u v).getD i false)) :
    RepSizeAtMost A (s+(2*n-5)) := by
  apply replaceCovered hn A pre post g out pp qq rep sz L
    (fun i hi => Nat.lt_of_lt_of_le (ports i hi) (Nat.le_add_right _ _)) len
  intro u v
  rw [cover]
  apply list_any_congr
  intro i hi
  exact (stable_raw pre u v i (ports i hi)).symm

noncomputable def shoreList {n : Nat} (R S : Finset (Fin n)) : List Nat :=
  R.toList.map Fin.val ++ S.toList.map (fun i => n+i.val)

theorem shore_ports {n : Nat} (R S : Finset (Fin n)) (i : Nat) (hi : i∈shoreList R S) : i<n+n := by
  rcases List.mem_append.mp hi with h|h
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    have h:=a.isLt; omega
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    have h:=a.isLt; omega

theorem shore_eval {n : Nat} (R S : Finset (Fin n)) (u v : Fin n) :
    (shoreList R S).any (fun i => (oneEach u v).getD i false)=decide (u∈R ∨ v∈S) := by
  rw [Bool.eq_iff_iff,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,hbit⟩
    rcases List.mem_append.mp hi with h|h
    · obtain ⟨a,ha,rfl⟩:=List.mem_map.mp h
      rw [oneEach_getD_left _ _ _ a.isLt, decide_eq_true_eq] at hbit
      exact Or.inl ((Fin.ext hbit).symm ▸ (Finset.mem_toList.mp ha))
    · obtain ⟨a,ha,rfl⟩:=List.mem_map.mp h
      rw [oneEach_getD_right _ _ _ a.isLt,decide_eq_true_eq] at hbit
      exact Or.inr ((Fin.ext hbit).symm ▸ (Finset.mem_toList.mp ha))
  · rintro (h|h)
    · refine ⟨u.val,List.mem_append_left _ (List.mem_map.mpr ⟨u,Finset.mem_toList.mpr h,rfl⟩),?_⟩
      rw [oneEach_getD_left _ _ _ u.isLt];simp
    · refine ⟨n+v.val,List.mem_append_right _ (List.mem_map.mpr ⟨v,Finset.mem_toList.mpr h,rfl⟩),?_⟩
      rw [oneEach_getD_right _ _ _ v.isLt];simp

theorem rectangle {n s : Nat} (hn : 3≤n) (A : Fin n → Fin n → Bool)
    (pre post : List Gate) (i out : Nat)
    (pp : Legal pre) (qq : Legal post)
    (rep : Represents A (⟨(pre++[⟨.not,[i]⟩])++post,out⟩ : Circuit))
    (sz : pre.length + 1 + post.length ≤ s)
    (R S : Finset (Fin n)) (large : 3≤R.card+S.card)
    (rect : ∀ u v : Fin n, (bank pre (oneEach u v)).getD i false=decide (u∈R ∧ v∈S)) :
    RepSizeAtMost A (s+(2*n-5)) := by
  apply rawCover hn A pre post ⟨.not,[i]⟩ out pp qq rep sz (shoreList Rᶜ Sᶜ) (shore_ports _ _)
  · have hr : R.card≤n := by simpa using R.card_le_univ
    have hs : S.card≤n := by simpa using S.card_le_univ
    simp only [shoreList,List.length_append,List.length_map,Finset.length_toList,Finset.card_compl,Fintype.card_fin];omega
  · intro u v
    rw [shore_eval]
    change decide (u∈Rᶜ ∨ v∈Sᶜ) = !( (bank pre (oneEach u v)).getD i false)
    rw [rect]
    by_cases a : u∈R <;> by_cases b : v∈S <;> simp [a,b]

theorem oneShore {n s : Nat} (hn : 3≤n) (A : Fin n → Fin n → Bool)
    (pre post : List Gate) (i out : Nat) (pp : Legal pre) (qq : Legal post)
    (rep : Represents A (⟨(pre++[⟨.not,[i]⟩])++post,out⟩ : Circuit))
    (sz : pre.length + 1 + post.length ≤ s)
    (h : (∃ f : Fin n → Bool, ∀ u v : Fin n, (bank pre (oneEach u v)).getD i false=f u) ∨
         (∃ f : Fin n → Bool, ∀ u v : Fin n, (bank pre (oneEach u v)).getD i false=f v)) :
    RepSizeAtMost A (s+(2*n-5)) := by
  classical
  rcases h with ⟨f,h⟩|⟨f,h⟩
  · apply rectangle hn A pre post i out pp qq rep sz (Finset.univ.filter (fun u => f u=true)) Finset.univ
    · simp <;> omega
    · intro u v; rw [h]; simp
  · apply rectangle hn A pre post i out pp qq rep sz Finset.univ (Finset.univ.filter (fun v => f v=true))
    · simp <;> omega
    · intro u v; rw [h]; simp

def aliasCopies (port : Nat) (post : List Gate) : List Gate :=
  post.map (fun g => if g.op=.not then ⟨.or,[port]⟩ else g)

def sameAt (port : Nat) : List Gate → List Bool → Prop
  | [], _ => True
  | g::gs,w => (g.op=.not → active g w = w.getD port false) ∧
    sameAt port gs (w++[active g w])

theorem alias_is_sound (port : Nat) : ∀ (gs : List Gate) (w : List Bool), sameAt port gs w →
    bank (aliasCopies port gs) w = bank gs w := by
  intro gs
  induction gs with
  | nil => intro w _;rfl
  | cons g gs ih =>
    intro w h
    obtain ⟨hg,ht⟩:=h
    by_cases op : g.op=.not
    · have val : active ⟨.or,[port]⟩ w=active g w := by
        rw [hg op];simp [active,GateOp.eval]
      change bank (aliasCopies port gs) (w++[active (if g.op=.not then ⟨.or,[port]⟩ else g) w]) =
        bank gs (w++[active g w])
      rw [if_pos op,val]
      exact ih _ ht
    · change bank (aliasCopies port gs) (w++[active (if g.op=.not then ⟨.or,[port]⟩ else g) w]) =
        bank gs (w++[active g w])
      rw [if_neg op]
      exact ih _ ht

theorem copyLegal (p : Nat) (gs : List Gate)
    (fan : ∀ g ∈ gs, ((g.op=.and ∨ g.op=.or) ∨ g.op=.not) ∧ g.inputs.length≤2) :
    Legal (aliasCopies p gs) := by
  intro g hg
  obtain ⟨f,hf,rfl⟩:=List.mem_map.mp hg
  by_cases yes : f.op=.not
  · simp [yes]
  · rw [if_neg yes]
    exact ⟨(fan f hf).1.resolve_right yes,(fan f hf).2⟩

theorem squash {n : Nat} (pre post : List Gate) (g : Gate) (out : Nat)
    (same : ∀ u v : Fin n, sameAt (n+n+pre.length) post (bank (pre++[g]) (oneEach u v)))
    (A : Fin n → Fin n → Bool) (rep : Represents A (⟨(pre++[g])++post,out⟩ : Circuit)) :
    Represents A (⟨(pre++[g])++aliasCopies (n+n+pre.length) post,out⟩ : Circuit) := by
  intro u v
  change (bank ((pre++[g])++aliasCopies (n+n+pre.length) post) (oneEach u v)).getD out false = _
  have step (L : List Gate) : bank ((pre++[g])++L) (oneEach u v) =
      bank L (bank (pre++[g]) (oneEach u v)) := wires_append _ _ _ _
  rw [step,alias_is_sound _ _ _ (same u v),← step]
  exact rep u v

theorem manySharedRect {n s : Nat} (hn : 3≤n) (A : Fin n → Fin n → Bool)
    (pre post : List Gate) (i out : Nat) (pp : Legal pre)
    (fan : ∀ g ∈ post, ((g.op=.and ∨ g.op=.or) ∨ g.op=.not) ∧ g.inputs.length≤2)
    (rep : Represents A (⟨(pre++[⟨.not,[i]⟩])++post,out⟩ : Circuit))
    (sz : pre.length+1+post.length≤s)
    (same : ∀ u v : Fin n, sameAt (n+n+pre.length) post (bank (pre++[⟨.not,[i]⟩]) (oneEach u v)))
    (R S : Finset (Fin n)) (large : 3≤R.card+S.card)
    (rect : ∀ u v : Fin n, (bank pre (oneEach u v)).getD i false=decide (u∈R ∧ v∈S)) :
    RepSizeAtMost A (s+(2*n-5)) := by
  exact rectangle hn A pre (aliasCopies _ post) i out pp (copyLegal _ post fan)
    (squash pre post _ out same A rep) (by simpa [aliasCopies] using sz) R S large rect

end PEqualNP.Outside.L_meta_19158.Splice
