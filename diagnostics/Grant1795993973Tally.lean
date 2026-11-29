import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_211

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : Finset α) : ℕ → Finset α → Prop
  | 0, available => goal ⊆ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : Finset α) : ℕ → Finset α → Prop
  | 0, s => s = goal
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : Finset α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨goal, h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : Finset α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + goal.card := by
  induction k generalizing s with
  | zero => change s = goal at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : Finset α} (D : α → Prop)
    (hd : ∃ w ∈ goal, D w) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = goal at h; simpa only [h] using hd
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : Finset α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = goal ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live


abbrev W := BitVec 16
def ops (x y : W) : List W := [x &&& y, x ||| y]

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 16 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 16) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 16) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 16, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 16 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 16 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 16 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 16 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))



def goals : Finset W := {65451,84}
def stockR : List W := [65031,56,448,65097,146,292]
def provision : List W := [65031,56,448,0,0,292,146,65097]
def narrow (k : Fin 16) : Fin 9 := ⟨if k.val<9 then k.val else 0,by split <;> omega⟩
def sample (k : Fin 16) : Fin 4 × Fin 4 :=
  (⟨(narrow k).val/3,by have := (narrow k).isLt; omega⟩,⟨3-(narrow k).val%3,by omega⟩)
def A (u v : Fin 4) := (1981 : Nat).testBit (4*u.val+v.val)
theorem sample_ok : ∀ k : Fin 16, provision.map (bit k) =
    PEqualNP.Represents.oneEach (sample k).1 (sample k).2 ∧
    bit k 65451 = A (sample k).1 (sample k).2 ∧ bit k 84 = !(A (sample k).1 (sample k).2) := by decide +kernel
def touched (g : Gate) := g.inputs.contains 3 || g.inputs.contains 4
def restCost (gs : List Gate) := (gs.filter fun g => !touched g).length
theorem rest_sum (gs : List Gate) : restCost gs + (gs.filter touched).length=gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases e : touched g <;> simp_all [restCost,List.filter_cons] <;> omega

private theorem zeroStep (w : List W) (g : Gate) (hg : legal g)
    (j : Nat) (jr : j ∈ g.inputs) (hzero : w.getD j 0=0) :
    ∃ z, (z=0 ∨ z∈w) ∧ ∀ k, step (w.map (bit k)) g=(w++[z]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,hlen⟩ := hg
  change op=.and ∨ op=.or at hop
  change args.length≤2 at hlen
  change j∈args at jr
  have shapes : args=[j] ∨ ∃ t, args=[j,t] ∨ args=[t,j] := by
    cases args with
    | nil => simp at jr
    | cons a tail =>
      cases tail with
      | nil =>
        have eq : j=a := by simpa using jr
        exact .inl (by rw [eq])
      | cons b rest =>
        cases rest with
        | nil =>
          simp only [List.mem_cons,List.not_mem_nil,or_false] at jr
          rcases jr with rfl|rfl
          · exact .inr ⟨b,.inl rfl⟩
          · exact .inr ⟨a,.inr rfl⟩
        | cons => simp only [List.length_cons] at hlen; omega
  rcases shapes with rfl|⟨t,hpair⟩
  · refine ⟨0,.inl rfl,?_⟩; intro k
    rcases hop with rfl|rfl <;> simp [step,GateOp.eval,read_bit,hzero,bit]
  · rcases hop with rfl|rfl
    · refine ⟨0,.inl rfl,?_⟩; intro k
      rcases hpair with rfl|rfl <;> simp [step,GateOp.eval,read_bit,hzero,bit]
    · refine ⟨w.getD t 0,read_wire w t,?_⟩; intro k
      rcases hpair with rfl|rfl <;> simp [step,GateOp.eval,read_bit,hzero,bit]

private theorem finish (w : List W) (av : Finset W) (hw : represents av w) (out : ℕ)
    (z : W) (hz : z ≠ 0) (hz' : z ≠ BitVec.allOnes 16)
    (he : ∀ k, (w.map (bit k)).getD out false = bit k z) : z ∈ av := by
  have hval : w.getD out 0 = z := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simpa only [read_bit, bit] using he ⟨i, hi⟩
  have hr := read_wire w out
  rw [hval] at hr
  rcases hr with h | hm
  · exact False.elim (hz h)
  · exact ((hw z hm).resolve_left hz).resolve_left hz'

private theorem compile (gs : List Gate) (out : W → ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (big : 4<w.length) (h3 : w.getD 3 0=0) (h4 : w.getD 4 0=0)
    (he : ∀ z ∈ goals, ∀ k, (gs.foldl step (w.map (bit k))).getD (out z) false = bit k z) :
    build basicOps goals (restCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    intro z hz
    exact finish w av hw (out z) z (fun eq => (by decide : (0 : W) ∉ goals) (eq ▸ hz))
      (fun eq => (by decide : BitVec.allOnes 16 ∉ goals) (eq ▸ hz)) (he z hz)
  | cons g gs ih =>
    have resumeNext {z : W} (hstep : ∀ k, step (w.map (bit k)) g=(w++[z]).map (bit k)) :
        ∀ av', represents av' (w++[z]) → build basicOps goals (restCost gs) av' := by
      intro av' hh
      apply ih (fun g' hh => hg g' (by simp [hh])) (w++[z]) av' hh (by simp <;> omega)
      · simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left (show 3<w.length by omega)] using h3
      · simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left big] using h4
      · intro t ht k; simpa only [List.foldl_cons,hstep] using he t ht k
    have appendOK {z : W} (h : z = 0 ∨ z = BitVec.allOnes 16 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · exact (List.mem_singleton.mp fresh) ▸ h
    cases ht : touched g with
    | true =>
      obtain ⟨j,hj,hz⟩ : ∃ j, j∈g.inputs ∧ w.getD j 0=0 := by
        simp only [touched,Bool.or_eq_true,List.contains_iff_mem] at ht
        rcases ht with h|h
        · exact ⟨3,h,h3⟩
        · exact ⟨4,h,h4⟩
      obtain ⟨z,shape,stepZ⟩ := zeroStep w g (hg g (by simp)) j hj hz
      have eq : restCost (g::gs)=restCost gs := by simp [restCost,ht]
      rw [eq]
      exact resumeNext stepZ av (appendOK (shape.elim Or.inl (hw _)))
    | false =>
      have eq : restCost (g::gs)=restCost gs+1 := by simp [restCost,ht]
      rw [eq]
      obtain ⟨z,hz,stepZ⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
      have fn := resumeNext stepZ
      rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
      · exact Or.inl (fn av (appendOK (.inl h)))
      · exact Or.inl (fn av (appendOK (.inr (.inl h))))
      · exact Or.inl (fn av (appendOK (.inr (.inr h))))
      · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_⟩
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
        · simp_all



theorem projected_cost (C : Circuit) (j : Nat) (hm : Monotone2 C)
    (hf : PEqualNP.Represents.Represents A C)
    (hn : PEqualNP.Represents.Represents (fun u v => !(A u v)) {C with output:=j}) :
    build basicOps goals (restCost C.gates) stockR.toFinset := by
  have chk : provision.all (fun z => decide (z=0 ∨ z=BitVec.allOnes 16 ∨ z∈stockR.toFinset))=true := by decide +kernel
  have supply : represents stockR.toFinset provision := fun z hz => of_decide_eq_true (List.all_eq_true.mp chk z hz)
  apply compile C.gates (fun t => if t=65451 then C.output else j) hm provision _
    supply (by decide) (by decide) (by decide)
  intro z hz k
  simp only [goals,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · rw [if_pos rfl,(sample_ok k).1,(sample_ok k).2.1]
    exact hf _ _
  · rw [if_neg (by decide),(sample_ok k).1,(sample_ok k).2.2]
    exact hn _ _

theorem read_cap (floor : ∀ k, build basicOps goals k stockR.toFinset → 12≤k)
    (C : Circuit) (j : Nat) (hm : Monotone2 C) (cap : C.size≤15)
    (hf : PEqualNP.Represents.Represents A C)
    (hn : PEqualNP.Represents.Represents (fun u v => !(A u v)) {C with output:=j}) :
    (C.gates.filter touched).length≤3 := by
  have h := floor _ (projected_cost C j hm hf hn)
  have t := rest_sum C.gates
  change C.gates.length≤15 at cap
  omega
end PEqualNP.Outside.L_clb_211
