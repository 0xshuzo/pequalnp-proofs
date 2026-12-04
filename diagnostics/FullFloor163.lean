import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_163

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


def goals : Finset W := {857, 64678}
def inputs : List W := [15,240,3840,61440,4369,8738,17476,34952]
def samp (k : Fin 16) : Fin 4 × Fin 4 := (⟨k.val / 4, by omega⟩,⟨k.val % 4, by omega⟩)
def A (u v : Fin 4) := (857 : ℕ).testBit (4 * u.val + v.val)
theorem input_rows : ∀ k : Fin 16,
  inputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by decide +kernel
theorem goal_rows : ∀ k : Fin 16, bit k 857 = A (samp k).1 (samp k).2 ∧
    bit k 64678 = !(A (samp k).1 (samp k).2) := by decide +kernel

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
    (he : ∀ z ∈ goals, ∀ k, (gs.foldl step (w.map (bit k))).getD (out z) false = bit k z) :
    build basicOps goals gs.length av := by
  induction gs generalizing w av with
  | nil =>
    intro z hz
    exact finish w av hw (out z) z (fun eq => (by decide : (0 : W) ∉ goals) (eq ▸ hz))
      (fun eq => (by decide : BitVec.allOnes 16 ∉ goals) (eq ▸ hz)) (he z hz)
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ t ∈ goals, ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD (out t) false = bit k t := by
      intro t ht k; simpa only [List.foldl_cons, hstep] using he t ht k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 16 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all


theorem joint_live (C : Circuit) (j : ℕ) (hg : Monotone2 C)
    (hr : PEqualNP.Represents.Represents A C)
    (hc : PEqualNP.Represents.Represents (fun u v => !(A u v)) {C with output := j}) :
    ∃ s ⊆ inputs.toFinset, live basicOps goals C.gates.length s := by
  apply compress
  apply compile C.gates (fun t => if t = 857 then C.output else j) hg inputs _
  · exact fun _ hu => .inr (.inr (List.mem_toFinset.mpr hu))
  · intro z hz k
    simp only [goals, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [if_pos rfl, input_rows k, (goal_rows k).1]
      exact hr (samp k).1 (samp k).2
    · rw [if_neg (by decide), input_rows k, (goal_rows k).2]
      exact hc (samp k).1 (samp k).2


abbrev Small := BitVec 4
def localOps (a b : Small) : Finset Small := ([a &&& b, a ||| b] : List Small).toFinset
abbrev allBits : Small := BitVec.allOnes 4
def constant (w : Small) : Prop := w = 0 ∨ w = allBits
instance (w : Small) : Decidable (constant w) := inferInstanceAs (Decidable (_ ∨ _))
def weight (φ : W → Small) (x : W) : ℕ := if constant (φ x) then 1 else 0
def mass (φ : W → Small) (s : Finset W) := ∑ x ∈ s, weight φ x
def stock (φ : W → Small) (s : Finset W) := insert 0 (insert allBits (s.image φ))

theorem build_lift {T S U : Finset Small} {d : ℕ} (h : build localOps T d U) (hu : U ⊆ S) :
    build localOps T d S := by
  induction d generalizing S U with
  | zero => exact Finset.Subset.trans h hu
  | succ d ih =>
    rcases h with skip | ⟨a,ha,b,hb,hn,z,hz,tail⟩
    · exact Or.inl (ih skip hu)
    · exact Or.inr ⟨a,hu ha,b,hu hb,hn,z,hz,ih tail (Finset.insert_subset_insert _ hu)⟩

theorem weight_le (φ : W → Small) (x : W) : weight φ x ≤ 1 := by
  unfold weight; split <;> omega

theorem mass_insert_le (φ : W → Small) (r : Finset W) (a : W) :
    mass φ (insert a r) ≤ weight φ a + mass φ r := by
  by_cases h : a ∈ r
  · simp [Finset.insert_eq_of_mem h]
  · simp [mass,Finset.sum_insert h]

theorem stock_closed (φ : W → Small) {a b z : W} (hz : φ z ∈ localOps (φ a) (φ b))
    (ha : constant (φ a) ∨ constant (φ b)) :
    constant (φ z) ∨ φ z = φ a ∨ φ z = φ b := by
  simp only [localOps, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  have la (x : Small) : allBits &&& x = x := BitVec.allOnes_and
  have ra (x : Small) : x &&& allBits = x := BitVec.and_allOnes
  have lo (x : Small) : allBits ||| x = allBits := BitVec.allOnes_or
  have ro (x : Small) : x ||| allBits = allBits := BitVec.or_allOnes
  rcases hz with h|h <;> rw [h] <;>
    rcases ha with (ca|ca)|(cb|cb) <;> first | rw [ca] | rw [cb]
  all_goals (try simp only [la,ra,lo,ro]) <;> simp [constant]

theorem contract_aux (φ : W → Small) (hom : ∀ a b z, z ∈ basicOps a b → φ z ∈ localOps (φ a) (φ b))
    {T : Finset W} (nc : ∀ t ∈ T, ¬constant (φ t)) {n : ℕ} {s : Finset W}
    (h : live basicOps T n s) :
    ∃ q, build localOps (T.image φ) q (stock φ s) ∧ q + mass φ s ≤ n := by
  induction n generalizing s with
  | zero =>
    change s = T at h
    subst s
    have zero : mass φ T = 0 := Finset.sum_eq_zero fun i hi => by simp [weight,nc i hi]
    exact ⟨0,fun _ hu => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),by simp [zero]⟩
  | succ n ih =>
    rcases h with skip|⟨a,ha,b,hb,hn,z,hz,hout,r,eq,tail⟩
    · obtain ⟨q,hb,le⟩ := ih skip
      exact ⟨q,hb,by omega⟩
    · subst s
      have nz : z ∉ r := fun hr => hout (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))
      have hz' := hom a b z hz
      obtain ⟨q,hb,le⟩ := ih tail
      have m1 := mass_insert_le φ (insert b r) a
      have m2 := mass_insert_le φ r b
      have mz : mass φ (insert z r) = weight φ z + mass φ r := by simp [mass,nz]
      rw [mz] at le
      let S := stock φ (insert a (insert b r))
      have ha' : φ a ∈ S := by simp [S,stock]
      have hb' : φ b ∈ S := by simp [S,stock]
      have lift (V : Finset Small) (hV : S ⊆ V) (hZ : φ z ∈ V) : stock φ (insert z r) ⊆ V := by
        intro x hx
        simp only [stock,Finset.image_insert,Finset.mem_insert] at hx
        rcases hx with rfl|rfl|rfl|hm
        · exact hV (by simp [S,stock])
        · exact hV (by simp [S,stock])
        · exact hZ
        · exact hV (by simp [S,stock,hm])
      by_cases c : constant (φ a) ∨ constant (φ b)
      · have got : φ z ∈ S := by
          rcases stock_closed φ hz' c with (eq|eq)|eq|eq
          · simp [S,stock,eq]
          · simp [S,stock,eq]
          · exact eq ▸ ha'
          · exact eq ▸ hb'
        refine ⟨q,build_lift hb (lift S (fun _ h => h) got),?_⟩
        by_cases ca : constant (φ a) <;> by_cases cb : constant (φ b)
        · have cz : constant (φ z) := by
            rcases stock_closed φ hz' c with h|h|h
            · exact h
            · exact h ▸ ca
            · exact h ▸ cb
          simp only [weight,if_pos ca,if_pos cb,if_pos cz] at m1 m2 le
          omega
        · simp only [weight,if_pos ca,if_neg cb] at m1 m2; omega
        · simp only [weight,if_neg ca,if_pos cb] at m1 m2; omega
        · exact False.elim (c.elim ca cb)
      · have ca : ¬constant (φ a) := fun t => c (.inl t)
        have cb : ¬constant (φ b) := fun t => c (.inr t)
        simp only [weight,if_neg ca,if_neg cb] at m1 m2
        by_cases same : φ a = φ b
        · have eq : φ z = φ a := by
            rw [← same] at hz'
            simpa [localOps] using hz'
          exact ⟨q,build_lift hb (lift S (fun _ h => h) (eq ▸ ha')),by omega⟩
        · exact ⟨q+1,Or.inr ⟨_,ha',_,hb',same,_,hz',build_lift hb (lift (insert (φ z) S)
             (fun _ h => Finset.mem_insert_of_mem h) (Finset.mem_insert_self _ _))⟩,by omega⟩


def atRow (code : Nat) (i : Fin 4) := (code >>> (4*i.val)) % 16
def proj (code : Nat) (w : W) : Small :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 4 => w.getLsbD (atRow code i))).cast List.length_ofFn
theorem proj_bit (code : Nat) (w : W) (i : Fin 4) :
    (proj code w).getLsbD i.val = w.getLsbD (atRow code i) := by
  simp only [proj,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
theorem proj_hom (code : Nat) (a b z : W) (hz : z∈basicOps a b) :
    proj code z∈localOps (proj code a) (proj code b) := by
  simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz
  simp only [localOps,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false]
  rcases hz with rfl|rfl
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [proj_bit code _ ⟨i,hi⟩, BitVec.getLsbD_and, BitVec.getLsbD_and,
      proj_bit code a ⟨i,hi⟩,proj_bit code b ⟨i,hi⟩]
  · right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [proj_bit code _ ⟨i,hi⟩,BitVec.getLsbD_or,BitVec.getLsbD_or,
      proj_bit code a ⟨i,hi⟩,proj_bit code b ⟨i,hi⟩]
def member (bank : BitVec 16) (v : Small) := bank.getLsbD v.toNat
def put (bank : BitVec 16) (v : Small) := bank ||| ((1 : BitVec 16) <<< v.toNat)
def board (ws : List Small) : BitVec 16 := ws.foldr (fun v b => put b v) 0
theorem member_put (s : BitVec 16) (v w : Small) :
    member (put s v) w = (member s w || (v==w)) := by
  simp only [member,put,BitVec.getLsbD_or]
  congr 1
  revert v w
  decide +kernel
theorem member_board (ws : List Small) (v : Small) : member (board ws) v = true ↔ v ∈ ws := by
  induction ws with
  | nil => simp [board,member]
  | cons a ws ih =>
    simp only [board,List.foldr_cons,member_put,Bool.or_eq_true,beq_iff_eq,List.mem_cons]
    change (member (board ws) v=true ∨ a=v) ↔ _
    rw [ih]; tauto
def allSmall : List Small := List.ofFn (fun i : Fin 16 => BitVec.ofNat 4 i.val)
theorem in_allSmall (w : Small) : w ∈ allSmall := by
  revert w; decide +kernel
def ready (T : List Small) (bank : BitVec 16) := T.all fun u => member bank u
def nextSmall (bank : BitVec 16) (rec : BitVec 16 → Bool) := allSmall.any fun a =>
  member bank a && allSmall.any fun b => member bank b &&
    ([a &&& b,a ||| b] : List Small).any fun z => !(member bank z) && rec (put bank z)
def smallSearch (T : List Small) : Nat → BitVec 16 → Bool
  | 0, bank => ready T bank
  | k+1, bank => ready T bank || nextSmall bank (smallSearch T k)
def extendSmall {S : Finset Small} {k n : Nat} {T : Finset Small} (h : build localOps T k S) (le : k ≤ n) :
    build localOps T n S := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem first_build {T S : Finset Small} {k : Nat} (h : build localOps T (k+1) S) :
    T⊆S ∨ ∃ a∈S, ∃ b∈S, ∃ z∈localOps a b, z∉S ∧ build localOps T k (insert z S) := by
  induction k with
  | zero =>
    rcases h with hh|⟨a,ha,b,hb,hne,z,hz,tail⟩
    · exact Or.inl hh
    · by_cases hm : z∈S
      · rw [Finset.insert_eq_of_mem hm] at tail; exact Or.inl tail
      · exact Or.inr ⟨a,ha,b,hb,z,hz,hm,tail⟩
  | succ k ih =>
    have lift (hh : build localOps T (k+1) S) : T ⊆ S ∨
        ∃ a∈S, ∃ b∈S, ∃ z∈localOps a b, z∉S ∧ build localOps T (k+1) (insert z S) := by
      rcases ih hh with h|⟨a,ha,b,hb,z,hz,hm,ht⟩
      · exact Or.inl h
      · exact Or.inr ⟨a,ha,b,hb,z,hz,hm,Or.inl ht⟩
    rcases h with hh|⟨a,ha,b,hb,hne,z,hz,tail⟩
    · exact lift hh
    · by_cases hm : z∈S
      · rw [Finset.insert_eq_of_mem hm] at tail; exact lift tail
      · exact Or.inr ⟨a,ha,b,hb,z,hz,hm,tail⟩
def members (s : BitVec 16) := (allSmall.filter fun w => member s w).toFinset
theorem mem_members {s : BitVec 16} {w : Small} : w ∈ members s ↔ member s w=true := by
  simp [members,in_allSmall]
theorem small_complete (T : List Small) (k : Nat) (bank : BitVec 16)
    (h : build localOps T.toFinset k (members bank)) : smallSearch T k bank=true := by
  induction k generalizing bank with
  | zero =>
    apply List.all_eq_true.mpr
    exact fun v hv => mem_members.mp (h (List.mem_toFinset.mpr hv))
  | succ k ih =>
    rcases first_build h with done|⟨a,ha,b,hb,z,hz,hn,tail⟩
    · simp only [smallSearch,Bool.or_eq_true]; left
      apply List.all_eq_true.mpr
      exact fun v hv => mem_members.mp (done (List.mem_toFinset.mpr hv))
    · have eq : members (put bank z) = insert z (members bank) := by
        apply Finset.ext; intro t
        simp only [Finset.mem_insert,mem_members,member_put,Bool.or_eq_true,beq_iff_eq]
        constructor <;> rintro (h|h)
        · right; exact h
        · left; exact h.symm
        · right; exact h.symm
        · left; exact h
      simp only [smallSearch,Bool.or_eq_true]; right
      apply List.any_eq_true.mpr
      refine ⟨a,in_allSmall a,Bool.and_eq_true_iff.mpr ⟨mem_members.mp ha,?_⟩⟩
      apply List.any_eq_true.mpr
      refine ⟨b,in_allSmall b,Bool.and_eq_true_iff.mpr ⟨mem_members.mp hb,?_⟩⟩
      apply List.any_eq_true.mpr
      refine ⟨z,List.mem_toFinset.mp hz,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
      · have hh : member bank z ≠ true := fun hx => hn (mem_members.mpr hx)
        cases e : member bank z <;> simp_all
      · apply ih; rw [eq]; exact tail


def subStock (u v : BitVec 16) : Bool := (u &&& v) == u
theorem subStock_iff (u v : BitVec 16) (h : subStock u v=true) : members u ⊆ members v := by
  have eq : u &&& v = u := beq_iff_eq.mp h
  intro t ht; apply mem_members.mpr
  have yes := mem_members.mp ht
  have hb := congrArg (fun x : BitVec 16 => x.getLsbD t.toNat) eq
  change (u &&& v).getLsbD t.toNat = u.getLsbD t.toNat at hb
  simp only [BitVec.getLsbD_and] at hb
  change u.getLsbD t.toNat=true at yes
  change v.getLsbD t.toNat=true
  rwa [yes,Bool.true_and] at hb

def below (xs : List (BitVec 16)) (s : BitVec 16) := xs.any (subStock s)
def goodFloor (T : List Small) (k : Nat) (xs : List (BitVec 16)) :=
  ∀ s, below xs s=true → ¬build localOps T.toFinset k (members s)
def nextFloor (T : List Small) (prev : List (BitVec 16)) (s : BitVec 16) : Bool :=
  !ready T s && !nextSmall s (fun n => !(below prev n))
theorem floor_step (T : List Small) (k : Nat) (curr prev : List (BitVec 16)) (old : goodFloor T k prev)
    (checks : curr.all (nextFloor T prev)=true) : goodFloor T (k+1) curr := by
  intro s h hs
  obtain ⟨u,hu,sub⟩ := List.any_eq_true.mp h
  have hx := build_lift hs (subStock_iff _ _ sub)
  have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks u hu)
  rcases first_build hx with done|⟨a,ha,b,hb,z,hz,hn,ht⟩
  · have rr : ready T u=true := List.all_eq_true.mpr fun v hv => mem_members.mp (done (List.mem_toFinset.mpr hv))
    simpa [rr] using ok.1
  · have eq : members (put u z) = insert z (members u) := by
      apply Finset.ext; intro t
      simp only [Finset.mem_insert,mem_members,member_put,Bool.or_eq_true,beq_iff_eq]
      grind
    have nope : below prev (put u z)=false := by
      apply Bool.eq_false_iff.mpr; intro hh
      exact old _ hh (eq.symm ▸ ht)
    have yes : nextSmall u (fun n => !(below prev n))=true := by
      apply List.any_eq_true.mpr
      refine ⟨a,in_allSmall a,Bool.and_eq_true_iff.mpr ⟨mem_members.mp ha,?_⟩⟩
      apply List.any_eq_true.mpr
      refine ⟨b,in_allSmall b,Bool.and_eq_true_iff.mpr ⟨mem_members.mp hb,?_⟩⟩
      apply List.any_eq_true.mpr
      refine ⟨z,List.mem_toFinset.mp hz,Bool.and_eq_true_iff.mpr ⟨?_,by simp [nope]⟩⟩
      have hh : member u z ≠ true := fun hh => hn (mem_members.mpr hh)
      cases h : member u z <;> simp_all
    simpa [yes] using ok.2
theorem floor_zero (T : List Small) (xs : List (BitVec 16)) (hh : xs.all (fun s => !(ready T s))=true) :
    goodFloor T 0 xs := by
  intro s h hs
  obtain ⟨u,hu,sub⟩ := List.any_eq_true.mp h
  have sup := build_lift hs (subStock_iff _ _ sub)
  have rr : ready T u=true := List.all_eq_true.mpr fun v hv => mem_members.mp (sup (List.mem_toFinset.mpr hv))
  simpa [rr] using List.all_eq_true.mp hh u hu
def stock1_0 : List (BitVec 16) := [49151, 65533]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_0 : goodFloor ([1, 14] : List Small) 0 stock1_0 :=
  floor_zero _ _ (by decide +kernel)
def stock1_1 : List (BitVec 16) := [43775, 43967, 44975, 48059, 49149, 56797, 62965, 64981, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_1 : goodFloor ([1, 14] : List Small) 1 stock1_1 :=
  floor_step _ 0 _ _ floor1_0 (by decide +kernel)
def stock1_2 : List (BitVec 16) := [43775, 43965, 44975, 48059, 48597, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_2 : goodFloor ([1, 14] : List Small) 2 stock1_2 :=
  floor_step _ 1 _ _ floor1_1 (by decide +kernel)
def stock1_3 : List (BitVec 16) := [43413, 43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_3 : goodFloor ([1, 14] : List Small) 3 stock1_3 :=
  floor_step _ 2 _ _ floor1_2 (by decide +kernel)
def stock1_4 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_4 : goodFloor ([1, 14] : List Small) 4 stock1_4 :=
  floor_step _ 3 _ _ floor1_3 (by decide +kernel)
def stock1_5 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_5 : goodFloor ([1, 14] : List Small) 5 stock1_5 :=
  floor_step _ 4 _ _ floor1_4 (by decide +kernel)
def stock1_6 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_6 : goodFloor ([1, 14] : List Small) 6 stock1_6 :=
  floor_step _ 5 _ _ floor1_5 (by decide +kernel)
def stock1_7 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_7 : goodFloor ([1, 14] : List Small) 7 stock1_7 :=
  floor_step _ 6 _ _ floor1_6 (by decide +kernel)
def stock1_8 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_8 : goodFloor ([1, 14] : List Small) 8 stock1_8 :=
  floor_step _ 7 _ _ floor1_7 (by decide +kernel)
def stock1_9 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_9 : goodFloor ([1, 14] : List Small) 9 stock1_9 :=
  floor_step _ 8 _ _ floor1_8 (by decide +kernel)
def stock1_10 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_10 : goodFloor ([1, 14] : List Small) 10 stock1_10 :=
  floor_step _ 9 _ _ floor1_9 (by decide +kernel)
def stock1_11 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_11 : goodFloor ([1, 14] : List Small) 11 stock1_11 :=
  floor_step _ 10 _ _ floor1_10 (by decide +kernel)
def stock3_0 : List (BitVec 16) := [61439, 65527]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_0 : goodFloor ([3, 12] : List Small) 0 stock3_0 :=
  floor_zero _ _ (by decide +kernel)
def stock3_1 : List (BitVec 16) := [44799, 45039, 52991, 53231, 61431, 63475, 63477, 65395, 65397]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_1 : goodFloor ([3, 12] : List Small) 1 stock3_1 :=
  floor_step _ 0 _ _ floor3_0 (by decide +kernel)
def stock3_2 : List (BitVec 16) := [36591, 43775, 44791, 44975, 45031, 52479, 52983, 53199, 53223, 59379, 59381, 61299, 61301, 62451, 62965, 63345, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_2 : goodFloor ([3, 12] : List Small) 2 stock3_2 :=
  floor_step _ 1 _ _ floor3_1 (by decide +kernel)
def stock3_3 : List (BitVec 16) := [36583, 42739, 42741, 42979, 42981, 43775, 44659, 44661, 44899, 44901, 44975, 50931, 50933, 51171, 51173, 52479, 52851, 52853, 53091, 53093, 53199, 59249, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_3 : goodFloor ([3, 12] : List Small) 3 stock3_3 :=
  floor_step _ 2 _ _ floor3_2 (by decide +kernel)
def stock3_4 : List (BitVec 16) := [34531, 34533, 36451, 36453, 42609, 42849, 43775, 44975, 50801, 51041, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_4 : goodFloor ([3, 12] : List Small) 4 stock3_4 :=
  floor_step _ 3 _ _ floor3_3 (by decide +kernel)
def stock3_5 : List (BitVec 16) := [34401, 43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_5 : goodFloor ([3, 12] : List Small) 5 stock3_5 :=
  floor_step _ 4 _ _ floor3_4 (by decide +kernel)
def stock3_6 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_6 : goodFloor ([3, 12] : List Small) 6 stock3_6 :=
  floor_step _ 5 _ _ floor3_5 (by decide +kernel)
def stock3_7 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_7 : goodFloor ([3, 12] : List Small) 7 stock3_7 :=
  floor_step _ 6 _ _ floor3_6 (by decide +kernel)
def stock3_8 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_8 : goodFloor ([3, 12] : List Small) 8 stock3_8 :=
  floor_step _ 7 _ _ floor3_7 (by decide +kernel)
def stock3_9 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_9 : goodFloor ([3, 12] : List Small) 9 stock3_9 :=
  floor_step _ 8 _ _ floor3_8 (by decide +kernel)
def stock3_10 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_10 : goodFloor ([3, 12] : List Small) 10 stock3_10 :=
  floor_step _ 9 _ _ floor3_9 (by decide +kernel)
def stock3_11 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_11 : goodFloor ([3, 12] : List Small) 11 stock3_11 :=
  floor_step _ 10 _ _ floor3_10 (by decide +kernel)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind


def unitSep (i j : Nat) (w : W) := w.getLsbD i && !(w.getLsbD j)
theorem unitSep_gate (i j : Nat) (a b z : W) (h : z ∈ basicOps a b)
    (hd : unitSep i j z = true) : unitSep i j a = true ∨ unitSep i j b = true := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h
  unfold unitSep at hd ⊢
  rcases h with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD i <;> cases a.getLsbD j <;>
    cases b.getLsbD i <;> cases b.getLsbD j <;> simp

def cover (pairs : List (Nat × Nat)) (ws : List W) : Bool :=
  pairs.all fun ij => ws.any (unitSep ij.1 ij.2)

def validPairs (T : Finset W) (pairs : List (Nat × Nat)) : Prop :=
  ∀ ij ∈ pairs, ∃ w ∈ T, unitSep ij.1 ij.2 w = true

theorem cover_live {T : Finset W} {pairs : List (Nat × Nat)} (hp : validPairs T pairs)
    {k : Nat} {ws : List W} (h : live basicOps T k ws.toFinset) : cover pairs ws = true := by
  apply List.all_eq_true.mpr
  intro ij hij
  obtain ⟨w,hw,hd⟩ := live_separates (fun v => unitSep ij.1 ij.2 v = true)
    (hp ij hij) (unitSep_gate ij.1 ij.2) h
  exact List.any_eq_true.mpr ⟨w,List.mem_toFinset.mp hw,hd⟩

def finalBank (T ws : List W) : Bool := T.all fun w => ws.contains w

theorem finalBank_true {T ws : List W} (hd : ws.toFinset=T.toFinset) : finalBank T ws=true := by
  apply List.all_eq_true.mpr
  intro w hw
  apply List.contains_iff_mem.mpr
  exact List.mem_toFinset.mp (hd.symm ▸ List.mem_toFinset.mpr hw)

def stepTest (ws : List W) (next : List W → Bool) :=
  (pairs ws).any fun (a,b,r) =>
    (ops a b).any fun z => !(ws.contains z) && (keepChoices a b r).any fun kept => next (z::kept)

theorem stepTest_pos {T : Finset W} {ws : List W} (hn : ws.Nodup) {k : Nat}
    (h : live basicOps T (k+1) ws.toFinset) (nd : ws.toFinset ≠ T)
    (next : List W → Bool) (ht : ∀ xs, xs.Nodup → live basicOps T k xs.toFinset → next xs=true) :
    stepTest ws next=true := by
  rcases first_live h with done|⟨a,ha,b,hb,hab,z,hz,hout,needed,hs,tail⟩
  · exact False.elim (nd done)
  obtain ⟨r,hm,hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
  have go {a b : W} (perm : ws.Perm (a::b::r)) (hs : ws.toFinset=insert a (insert b needed))
      (hz : z∈basicOps a b) : (ops a b).any (fun z => !(ws.contains z) &&
      (keepChoices a b r).any (fun kept => next (z::kept))) = true := by
    obtain ⟨kept,hk,hnd,heq⟩ := recover_kept perm hn hs
    have hneg : z ∉ ws := fun hh => hout (List.mem_toFinset.mpr hh)
    have hneg' : z ∉ kept := by
      intro hh; apply hout; rw [hs]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (heq ▸ List.mem_toFinset.mpr hh))
    have hst : live basicOps T k (z::kept).toFinset := by simpa only [List.toFinset_cons, heq] using tail
    apply List.any_eq_true.mpr
    refine ⟨z,List.mem_toFinset.mp hz,?_⟩
    apply Bool.and_eq_true_iff.mpr
    exact ⟨by simpa using hneg,List.any_eq_true.mpr ⟨kept,hk,ht _ (List.nodup_cons.mpr ⟨hneg',hnd⟩) hst⟩⟩
  apply List.any_eq_true.mpr
  rcases hm with hh|hh
  · exact ⟨(a,b,r),hh,go hp hs hz⟩
  · exact ⟨(b,a,r),hh,go (hp.trans (.swap _ _ _)) (by rw [hs,Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (T : List W) (ps : List (Nat × Nat)) : Nat → List W → Bool
  | 0, ws => finalBank T ws
  | k+1, ws => decide (ws.length ≤ k+1+T.length) && cover ps ws && (finalBank T ws || stepTest ws (search T ps k))

theorem search_live (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (k : Nat) (ws : List W) (hn : ws.Nodup) (hl : live basicOps T.toFinset k ws.toFinset) :
    search T ps k ws=true := by
  induction k generalizing ws with
  | zero => exact finalBank_true hl
  | succ k ih =>
    have hc := live_card hl
    rw [List.toFinset_card_of_nodup hn] at hc
    have hs : T.toFinset.card ≤ T.length := List.toFinset_card_le T
    have hw : ws.length ≤ k+1+T.length := by omega
    simp only [search, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    refine ⟨⟨hw,cover_live hp hl⟩,?_⟩
    by_cases done : ws.toFinset=T.toFinset
    · exact Or.inl (finalBank_true done)
    · exact Or.inr (stepTest_pos hn hl done _ ih)

theorem all_start (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (ins : List W) (hn : ins.Nodup) (k : Nat)
    (h : ∃ s ⊆ ins.toFinset, live basicOps T.toFinset k s) :
    ins.sublists.any (search T ps k)=true := by
  obtain ⟨s,hsub,hl⟩ := h
  let ws := ins.filter (fun w => decide (w∈s))
  have he : ws.toFinset=s := by
    ext v
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun hv => ⟨List.mem_toFinset.mp (hsub hv),hv⟩⟩
  apply List.any_eq_true.mpr
  exact ⟨ws,List.mem_sublists.mpr List.filter_sublist,search_live T ps hp k ws (hn.filter _) (he ▸ hl)⟩

def targets : List W := [857,64678]
def flags : List (Nat × Nat) :=
  ((List.range 16).flatMap fun i => (List.range 16).map fun j => (i,j)).filter
    fun ij => targets.any (unitSep ij.1 ij.2)
theorem valid_flags : validPairs targets.toFinset flags := by
  intro ij hij
  obtain ⟨_, hh⟩ := List.mem_filter.mp hij
  obtain ⟨z,hz,good⟩ := List.any_eq_true.mp hh
  exact ⟨z,List.mem_toFinset.mpr hz,good⟩
theorem lift_live_budget {d n : Nat} {T s : Finset W} (h : live basicOps T d s) (le : d≤n) :
    live basicOps T n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem force_search {C : Circuit} {j k : Nat} (hm : Monotone2 C) (hs : C.size ≤ k)
    (hf : PEqualNP.Represents.Represents A C)
    (hc : PEqualNP.Represents.Represents (fun u v => !(A u v)) {C with output := j}) :
    inputs.sublists.any (search targets flags k)=true := by
  obtain ⟨s,hu,hl⟩ := joint_live C j hm hf hc
  apply all_start targets flags valid_flags inputs (by decide) k
  exact ⟨s,hu,by simpa [goals,targets] using lift_live_budget hl hs⟩


def shape (b : Bool) : List Small := if b then [3,12] else [1,14]
def floors (b : Bool) : Nat → List (BitVec 16)
  | 0 => if b then stock3_0 else stock1_0
  | 1 => if b then stock3_1 else stock1_1
  | 2 => if b then stock3_2 else stock1_2
  | 3 => if b then stock3_3 else stock1_3
  | 4 => if b then stock3_4 else stock1_4
  | 5 => if b then stock3_5 else stock1_5
  | 6 => if b then stock3_6 else stock1_6
  | 7 => if b then stock3_7 else stock1_7
  | 8 => if b then stock3_8 else stock1_8
  | 9 => if b then stock3_9 else stock1_9
  | 10 => if b then stock3_10 else stock1_10
  | 11 => if b then stock3_11 else stock1_11
  | _ => []
theorem floors_safe (b : Bool) (k : Nat) : goodFloor (shape b) k (floors b k) := by
  by_cases lim : k ≤ 11
  · interval_cases k <;> cases b <;> first
    | exact floor1_0
    | exact floor3_0
    | exact floor1_1
    | exact floor3_1
    | exact floor1_2
    | exact floor3_2
    | exact floor1_3
    | exact floor3_3
    | exact floor1_4
    | exact floor3_4
    | exact floor1_5
    | exact floor3_5
    | exact floor1_6
    | exact floor3_6
    | exact floor1_7
    | exact floor3_7
    | exact floor1_8
    | exact floor3_8
    | exact floor1_9
    | exact floor3_9
    | exact floor1_10
    | exact floor3_10
    | exact floor1_11
    | exact floor3_11
  · have e : ∃ n, k=n+12 := ⟨k-12,by omega⟩
    obtain ⟨n,rfl⟩ := e
    intro s h; simp [floors,below] at h

def imageTargets (T : List W) (code : Nat) := (T.map (proj code)).toFinset
def gateCredit (ws : List W) (code : Nat) := mass (proj code) ws.toFinset
def projectedStock (ws : List W) (code : Nat) := board (0::allBits::ws.map (proj code))
def checkCut (T : List W) (k : Nat) (ws : List W) (b : Bool) (code : Nat) : Bool :=
  decide (imageTargets T code = (shape b).toFinset) &&
   (decide (k < gateCredit ws code) || below (floors b (k-gateCredit ws code)) (projectedStock ws code))
theorem checkCut_sound (T : List W) (k : Nat) (ws : List W) (b : Bool) (code : Nat)
    (chk : checkCut T k ws b code=true) : ¬live basicOps T.toFinset k ws.toFinset := by
  intro h
  have H := Bool.and_eq_true_iff.mp chk
  have im : T.toFinset.image (proj code) = (shape b).toFinset := by
    have eq := of_decide_eq_true H.1
    change imageTargets T code = (shape b).toFinset at eq
    rw [←eq]; ext t; simp [imageTargets]
  have nc : ∀ t∈T.toFinset, ¬constant (proj code t) := by
    intro t ht hc
    have hm : proj code t ∈ (shape b).toFinset := im ▸ Finset.mem_image_of_mem _ ht
    have nn : ∀ u ∈ (shape b).toFinset, ¬constant u := by cases b <;> decide +kernel
    exact nn _ hm hc
  obtain ⟨q,hb,le⟩ := contract_aux (proj code) (proj_hom code) nc h
  change q + gateCredit ws code ≤ k at le
  have casesCut := H.2
  rw [Bool.or_eq_true] at casesCut
  rcases casesCut with cc|bad
  · have := of_decide_eq_true cc; omega
  · apply floors_safe b _ _ bad
    apply extendSmall _ (show q ≤ k-gateCredit ws code by omega)
    rw [im] at hb
    apply build_lift hb
    intro v hv
    apply mem_members.mpr
    apply (member_board _ _).mpr
    simpa [stock] using hv

theorem blockedConst {T : Finset W} (nc : ∀ w ∈ T, w ≠ 0 ∧ w ≠ BitVec.allOnes 16)
    {k : Nat} {s : Finset W} (h : live basicOps T k s) :
    ∀ w∈s, w≠0 ∧ w≠BitVec.allOnes 16 := by
  induction k generalizing s with
  | zero => change s=T at h; exact h ▸ nc
  | succ k ih =>
    rcases h with h|⟨a,ha,b,hb,hn,z,hz,notOld,r,eq,tail⟩
    · exact ih h
    · intro w hw
      by_cases hr : w∈r
      · exact ih tail w (Finset.mem_insert_of_mem hr)
      · have hp : w=a ∨ w=b := by rw [eq] at hw; simpa [hr] using hw
        have child := ih tail z (Finset.mem_insert_self _ _)
        have za : z ≠ a := fun h => notOld (h ▸ ha)
        have zb : z ≠ b := fun h => notOld (h ▸ hb)
        simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz
        have la (x : W) : BitVec.allOnes 16 &&& x=x := BitVec.allOnes_and
        have ra (x : W) : x &&& BitVec.allOnes 16=x := BitVec.and_allOnes
        have lo (x : W) : BitVec.allOnes 16 ||| x=BitVec.allOnes 16 := BitVec.allOnes_or
        have ro (x : W) : x ||| BitVec.allOnes 16=BitVec.allOnes 16 := BitVec.or_allOnes
        rcases hp with rfl|rfl <;> constructor <;> intro bad <;>
          rcases hz with hz|hz <;> rw [bad] at hz <;>
          (try simp only [la,ra,lo,ro] at hz) <;> simp_all



theorem nonconstantList (T : List W)
    (small : T.all (fun w => decide (w≠0 ∧ w≠BitVec.allOnes 16))=true) :
    ∀ w ∈ T.toFinset, w≠0 ∧ w≠BitVec.allOnes 16 := by
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp small w (List.mem_toFinset.mp hw))

def sortBank (ws : List W) := ws.insertionSort (fun a b => a.toNat ≤ b.toNat)
def bankLT : List W → List W → Bool
  | [],[] => false
  | [],_::_ => true
  | _::_,[] => false
  | a::aa,b::bb => decide (a.toNat < b.toNat) || ((a==b) && bankLT aa bb)
inductive Cache where
  | leaf
  | node (src : List W) (tag : Nat) (left right : Cache)
def Cache.contains : Cache → List W → Bool
  | .leaf,_ => false
  | .node src _ l r,ws => if src=ws then true else if bankLT ws src then l.contains ws else r.contains ws
def Cache.inspect (p : List W → Nat → Bool) : Cache → Bool
  | .leaf => true
  | .node src tag l r => p src tag && l.inspect p && r.inspect p
theorem Cache.sound {p : List W → Nat → Bool} {tree : Cache} (hp : tree.inspect p=true)
    (ws : List W) (hit : tree.contains ws=true) : ∃ tag,p ws tag=true := by
  induction tree with
  | leaf => simp [Cache.contains] at hit
  | node src tag l r ihL ihR =>
    simp only [Cache.inspect,Bool.and_eq_true] at hp
    change (if src=ws then true else if bankLT ws src then l.contains ws else r.contains ws)=true at hit
    split at hit
    · rename_i eq; exact ⟨tag,eq ▸ hp.1.1⟩
    · split at hit
      · exact ihL hp.1.2 hit
      · exact ihR hp.2 hit

def knownSafe (T : List W) (k : Nat) (tree : Cache) := ∀ w, tree.contains w=true →
  w.Nodup → ¬live basicOps T.toFinset k w.toFinset

def candidate (T : List W) (flags : List (Nat × Nat)) (k : Nat) (prev : Cache) (ws : List W) :=
  decide (ws.length ≤ k+T.length) && !(ws.contains 0 || ws.contains (BitVec.allOnes 16)) &&
    cover flags ws && (if k=0 then finalBank T ws else !(prev.contains (sortBank ws)))

theorem candidate_live (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (k : Nat) (prev : Cache)
    (old : knownSafe T k prev) {ws : List W} (hn : ws.Nodup) (h : live basicOps T.toFinset k ws.toFinset) :
    candidate T ps k prev ws=true := by
  have cap := live_card h
  rw [List.toFinset_card_of_nodup hn] at cap
  have len := List.toFinset_card_le T
  have clip := blockedConst nc h
  have hz : (0 : W) ∉ ws := fun e => (clip _ (List.mem_toFinset.mpr e)).1 rfl
  have ho : BitVec.allOnes 16 ∉ ws := fun e => (clip _ (List.mem_toFinset.mpr e)).2 rfl
  simp only [candidate,Bool.and_eq_true]
  refine ⟨⟨⟨by exact decide_eq_true (by omega),by simp [hz,ho] <;> exact ⟨hz,ho⟩⟩,cover_live hp h⟩,?_⟩
  split
  · rename_i eq; subst k; exact finalBank_true h
  · have sort : (sortBank ws).Perm ws := List.perm_insertionSort _ _
    have eq : (sortBank ws).toFinset=ws.toFinset := by ext u; exact List.mem_toFinset.trans (sort.mem_iff.trans List.mem_toFinset.symm)
    have no : prev.contains (sortBank ws) ≠ true := fun hit => old _ hit (sort.nodup_iff.mpr hn) (eq.symm ▸ h)
    cases e : prev.contains (sortBank ws) <;> simp_all

def audit (T : List W) (ps : List (Nat×Nat)) (k : Nat) (prev : Cache) (ws : List W) (tag : Nat) :=
  if tag=0 then !(finalBank T ws || stepTest ws (candidate T ps k prev))
  else checkCut T (k+1) ws (decide (65536 ≤ tag-1)) ((tag-1) % 65536)
theorem safe_layer (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (k : Nat) (prev next : Cache) (old : knownSafe T k prev)
    (ok : next.inspect (audit T ps k prev)=true) : knownSafe T (k+1) next := by
  intro ws hit hn h
  obtain ⟨tag,good⟩ := Cache.sound ok ws hit
  by_cases eq : tag=0
  · simp only [audit,if_pos eq,Bool.not_eq_true'] at good
    have yes : (finalBank T ws || stepTest ws (candidate T ps k prev))=true := by
      rw [Bool.or_eq_true]
      by_cases done : ws.toFinset=T.toFinset
      · exact Or.inl (finalBank_true done)
      · exact Or.inr (stepTest_pos hn h done _ (fun xs hnd run => candidate_live T ps hp nc k prev old hnd run))
    simp_all
  · simp only [audit,if_neg eq] at good
    exact checkCut_sound _ _ _ _ _ good h

def pairList (T : List W) (m : Nat) :=
  ((List.range m).flatMap fun i => (List.range m).map fun j => (i,j)).filter
    fun ij => T.any (unitSep ij.1 ij.2)
theorem pairList_ok (T : List W) (m : Nat) : validPairs T.toFinset (pairList T m) := by
  intro ij hij
  obtain ⟨_,hh⟩ := List.mem_filter.mp hij
  obtain ⟨z,hz,ok⟩ := List.any_eq_true.mp hh
  exact ⟨z,List.mem_toFinset.mpr hz,ok⟩

namespace Minor0
def minorT := ([84, 65451] : List W)
def minorRaw := ([65031, 56, 448, 65097, 146, 292] : List W)
def minorPairs := pairList minorT 9

inductive Blob where
  | data (word : Nat)
  | branch (cut : Nat) (left right : Blob)
def Blob.read : Blob → Nat → Nat
  | .data w,_ => w
  | .branch m a b,i => if i < m then a.read i else b.read (i-m)
def grab (t : Blob) (i : Nat) := (t.read (i/8) >>> (7*(i%8))) % 128
def bankHash (ws : List W) := (ws.foldl (fun (h : Nat) w =>
  let x := w.toNat % 512 + 47
  h+(x*x*x*x*x)%4294967291) 0)%4294967291
def priced (T : List W) (ps : List (Nat×Nat)) (k : Nat) (tree : Cache)
    (hint : List W → Nat) (ws : List W) :=
  candidate T ps k tree ws && (let t:=hint ws
    (t == 0) || !(checkCut T k ws (decide (65536 ≤ t-1)) ((t-1)%65536)))
theorem priced_live (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (k : Nat) (tree : Cache) (hint : List W → Nat)
    (old : knownSafe T k tree) {ws : List W} (hn : ws.Nodup) (h : live basicOps T.toFinset k ws.toFinset) :
    priced T ps k tree hint ws=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨candidate_live T ps hp nc k tree old hn h,?_⟩
  let t:=hint ws
  have no := fun eq => checkCut_sound T k ws (decide (65536 ≤ t-1)) ((t-1)%65536) eq h
  change ((t == 0) || !(checkCut T k ws _ _))=true
  cases e : checkCut T k ws (decide (65536 ≤ t-1)) ((t-1)%65536) with
  | false => simp
  | true => exact (no e).elim
def pricedAudit (T : List W) (ps : List (Nat×Nat)) (k : Nat) (prev : Cache)
    (hint : List W → Nat) (ws : List W) (_ : Nat) :=
  !(finalBank T ws || stepTest ws (priced T ps k prev hint))
theorem safe_prices (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (k : Nat) (prev next : Cache) (hint : List W → Nat)
    (old : knownSafe T k prev) (ok : next.inspect (pricedAudit T ps k prev hint)=true) :
    knownSafe T (k+1) next := by
  intro ws hit hn h
  obtain ⟨tag,good⟩ := Cache.sound ok ws hit
  have yes : (finalBank T ws || stepTest ws (priced T ps k prev hint))=true := by
    rw [Bool.or_eq_true]
    by_cases done : ws.toFinset=T.toFinset
    · exact Or.inl (finalBank_true done)
    · exact Or.inr (stepTest_pos hn h done _ (fun xs hnd run => priced_live T ps hp nc k prev hint old hnd run))
  change (!(_ || _))=true at good
  rw [yes] at good
  contradiction
def tagTable : List Nat := [0,69699,69731,69733,77891,77923,77925,78147,78179,78181,86083,86115,86117,86339,86851,86885,94275,94307,94309,94531,94565,95075,95077,95555,95587,95589,98403,98627,98659,99139,99171,99173,99651,99683]
def hint0 (_ : List W) := 0
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def hint1 (_ : List W) := 0
def bank1 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (pricedAudit minorT minorPairs 0 bank0 hint0)=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ _ safe0 audit1
def hint2 (_ : List W) := 0
def bank2 : Cache := (.node [84, 186, 65319, 65481] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (pricedAudit minorT minorPairs 1 bank1 hint1)=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ _ safe1 audit2
def tab3 : Blob := (.branch 1 (.data 44427710038023) (.data 180224))
def hint3 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab3 (0 + ((h*1691237589+697568963)%4294967291)%4)) ^^^ (grab tab3 (4 + ((h*1937188280+1761626695)%4294967291)%4)) ^^^ (grab tab3 (8 + ((h*1366498744+3846329597)%4294967291)%4))) 0
def bank3 : Cache := (.node [56, 84, 146, 65319, 65481] 0 (.node [16, 68, 186, 65319, 65481] 0 (.node [4, 80, 186, 65319, 65481] 0 .leaf .leaf) (.node [20, 64, 186, 65319, 65481] 0 .leaf .leaf)) (.node [84, 186, 448, 65097, 65319] 0 (.node [84, 186, 292, 65031, 65481] 0 .leaf .leaf) .leaf))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (pricedAudit minorT minorPairs 2 bank2 hint2)=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ _ safe2 audit3
def tab4 : Blob := (.branch 20 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 92805718573056) (.data 16888775103741952)) (.data 8479437700303744)) (.branch 1 (.data 677299162779535) (.data 15802868323961862))) (.branch 3 (.branch 2 (.branch 1 (.data 2252212158201856) (.data 5055499468813)) (.data 7982496058705162)) (.branch 1 (.data 7376214436400669) (.data 563708333916177)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 6259042724873607) (.data 44670367515136)) (.data 12521242760511896)) (.branch 1 (.data 1156995493266433) (.data 49134491044480))) (.branch 3 (.branch 2 (.branch 1 (.data 7419511223386779) (.data 15221881407915286)) (.data 2911508426344064)) (.branch 1 (.data 7336017015081757) (.data 4047897738))))) (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 831126553216) (.data 57552839100032)) (.data 5739658759816861)) (.branch 1 (.data 2251839863308939) (.data 8390165))) (.branch 3 (.branch 2 (.branch 1 (.data 3941027687780225) (.data 5687739290748672)) (.data 3272049677)) (.branch 1 (.data 110982492192785) (.data 48384432195328)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 563403391369224) (.data 7419884090687872)) (.data 5198491557365918)) (.branch 1 (.data 17451901184671879) (.data 79236828709120))) (.branch 2 (.branch 1 (.data 15199651426929408) (.data 927712938753)) (.branch 1 (.data 136342155561858) (.data 50547712))))))
def hint4 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab4 (0 + ((h*2691511210+916865011)%4294967291)%103)) ^^^ (grab tab4 (103 + ((h*2746800266+1619609469)%4294967291)%103)) ^^^ (grab tab4 (206 + ((h*1789543985+1058864136)%4294967291)%103))) 0
def bank4 : Cache := (.node [20, 64, 186, 292, 65031, 65481] 0 (.node [16, 56, 68, 146, 65319, 65481] 0 (.node [4, 80, 186, 292, 65031, 65481] 0 (.node [4, 56, 80, 146, 65319, 65481] 0 (.node [4, 16, 64, 186, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [4, 186, 466, 65145, 65319, 65481] 0 (.node [4, 80, 186, 448, 65097, 65319] 0 .leaf .leaf) .leaf)) (.node [16, 186, 484, 65103, 65319, 65481] 0 (.node [16, 68, 186, 448, 65097, 65319] 0 (.node [16, 68, 186, 292, 65031, 65481] 0 .leaf .leaf) .leaf) (.node [20, 56, 64, 146, 65319, 65481] 0 .leaf .leaf))) (.node [56, 84, 146, 448, 65097, 65319] 0 (.node [56, 68, 146, 186, 65319, 65481] 0 (.node [20, 186, 448, 65097, 65319, 65481] 0 (.node [20, 64, 186, 448, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [56, 84, 146, 292, 65031, 65481] 0 .leaf .leaf)) (.node [84, 186, 292, 448, 65031, 65097] 0 (.node [80, 186, 292, 65031, 65319, 65481] 0 (.node [64, 186, 316, 65175, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [316, 466, 484, 65103, 65145, 65175] 0 .leaf .leaf))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (pricedAudit minorT minorPairs 3 bank3 hint3)=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ _ safe3 audit4
def tab5 : Blob := (.branch 302 (.branch 151 (.branch 76 (.branch 38 (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 4054999441426049) (.data 8545412693089821)) (.data 5749279478384268)) (.branch 1 (.data 2273796497309726) (.data 277701311299584))) (.branch 3 (.branch 2 (.branch 1 (.data 11355998220795960) (.data 172493461701516)) (.data 2261560447929620)) (.branch 1 (.data 13950081041920) (.data 8444249632670976)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 59310008860828) (.data 93082471105792)) (.data 70368779997065)) (.branch 1 (.data 2815168042337046) (.data 132525569608223))) (.branch 2 (.branch 1 (.data 3501781057275904) (.data 26688136522402944)) (.branch 1 (.data 2375975935855640) (.data 2282831242104064))))) (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 15288262507774848) (.data 19778290094972802)) (.data 5629500071103376)) (.branch 1 (.data 141016665423872) (.data 2823552578209803))) (.branch 3 (.branch 2 (.branch 1 (.data 8581001123366148) (.data 105622955966470)) (.data 241927454720783)) (.branch 1 (.data 9614821494423564) (.data 3422539215143060)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 5682619747304079) (.data 8444600683795469)) (.data 10797204453196555)) (.branch 1 (.data 7428304873327616) (.data 137447441460))) (.branch 2 (.branch 1 (.data 3572244559172482) (.data 11421830137185156)) (.branch 1 (.data 9205669962088505) (.data 7428304359817216)))))) (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 114353236312065) (.data 10243497049344266)) (.data 7425486280186880)) (.branch 1 (.data 14637695236162572) (.data 10142517502869504))) (.branch 3 (.branch 2 (.branch 1 (.data 7318604440027164) (.data 110329119899648)) (.data 16391625915810437)) (.branch 1 (.data 11259003632320512) (.data 4587931847558656)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 70371455966336) (.data 690770575495)) (.data 35514637946732544)) (.branch 1 (.data 11861703528644741) (.data 27682063461454087))) (.branch 2 (.branch 1 (.data 11848612178822069) (.data 2829394317968768)) (.branch 1 (.data 7367140497950223) (.data 620539559464463))))) (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 7881992731479552) (.data 611507786336897)) (.data 1853126453789584)) (.branch 1 (.data 18664368259345) (.data 24827599084471845))) (.branch 3 (.branch 2 (.branch 1 (.data 5630326055373719) (.data 14654810720681984)) (.data 9570462497996813)) (.branch 1 (.data 7353541570215936) (.data 12384905497626385)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 11259003948697912) (.data 17697740800657677)) (.data 4047199292325888)) (.branch 1 (.data 141321872343040) (.data 15793628236595200))) (.branch 2 (.branch 1 (.data 800793464881176) (.data 9104918377923855)) (.branch 1 (.data 8977031106439) (.data 32198132888666115))))))) (.branch 38 (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 17496188427289885) (.data 101158603457792)) (.data 289621139)) (.branch 1 (.data 15802666735229855) (.data 7318351588101768))) (.branch 3 (.branch 2 (.branch 1 (.data 602532659334272) (.data 10182517888076546)) (.data 7552238859)) (.branch 1 (.data 27619732117064854) (.data 71262097462528)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 2331071257691535) (.data 4614002074402816)) (.data 927837537536)) (.branch 1 (.data 83667870089472) (.data 760228316416))) (.branch 2 (.branch 1 (.data 7318349434359191) (.data 7415347605588870)) (.branch 1 (.data 3378217578662301) (.data 44428807046416))))) (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 12384901684954765) (.data 115250418425616)) (.data 43988545439259)) (.branch 1 (.data 27677632275580417) (.data 1214173614915840))) (.branch 3 (.branch 2 (.branch 1 (.data 2815100075492236) (.data 114486650781696)) (.data 14342407674365591)) (.branch 1 (.data 138265724168) (.data 15199997723708800)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 1689095766410880) (.data 18635083292705052)) (.data 14153469353345445)) (.branch 1 (.data 123599004469249) (.data 620475940260621))) (.branch 2 (.branch 1 (.data 10133348022665247) (.data 691001100434)) (.branch 1 (.data 9618535540065152) (.data 4504672069029388)))))) (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 11290543208533517) (.data 53188977970569)) (.data 48378538951040)) (.branch 1 (.data 7385081926779291) (.data 35470935014425344))) (.branch 3 (.branch 2 (.branch 1 (.data 14694326781087232) (.data 2864093572628493)) (.data 5630807645752846)) (.branch 1 (.data 13005985606094080) (.data 33821088802719376)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 30513996476452612) (.data 5630530326365468)) (.data 39587011364877)) (.branch 1 (.data 1760046996358528) (.data 7318973823912448))) (.branch 2 (.branch 1 (.data 2358692980752794) (.data 12992073404091008)) (.branch 1 (.data 57589688013190) (.data 7345802865281159))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 43989690482707) (.data 687476262528)) (.data 4772401892395264)) (.branch 1 (.data 17029243121027337) (.data 6223891657707136))) (.branch 2 (.branch 1 (.data 6761661720) (.data 12468671775883293)) (.branch 1 (.data 93255884604293) (.data 48380391507842)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 10177087453775382) (.data 1127898474236573)) (.data 9570667303490944)) (.branch 1 (.data 178509840384) (.data 7380956864316310))) (.branch 2 (.branch 1 (.data 16326373289558019) (.data 61576180777244)) (.branch 1 (.data 1125905856544768) (.data 3378049538180236)))))))) (.branch 76 (.branch 38 (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 11356376205116723) (.data 72224218284060)) (.data 3505900243521431)) (.branch 1 (.data 5071638666156292) (.data 97242354665600))) (.branch 3 (.branch 2 (.branch 1 (.data 7319244664473996) (.data 5673515498326926)) (.data 11307486867046413)) (.branch 1 (.data 3941307340816923) (.data 2252803806789645)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 7882261420920450) (.data 9422505987)) (.data 2251804113259264)) (.branch 1 (.data 5110739694141458) (.data 12504402145478535))) (.branch 2 (.branch 1 (.data 15771401500214288) (.data 12947850560441867)) (.branch 1 (.data 7318796100542208) (.data 26394453281539))))) (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 30500830564058503) (.data 92359792527360)) (.data 59141754191880)) (.branch 1 (.data 14716794072007808) (.data 4525624253632000))) (.branch 3 (.branch 2 (.branch 1 (.data 7463622393727241) (.data 10728003967486107)) (.data 11321155868688384)) (.branch 1 (.data 9570218242214400) (.data 96794604257304)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 29933757438296090) (.data 13200313552131)) (.data 18134973276194310)) (.branch 1 (.data 6755406154777860) (.data 7375870551474176))) (.branch 2 (.branch 1 (.data 3984941839007746) (.data 16889254563023645)) (.branch 1 (.data 6289730006290189) (.data 7951668109298944)))))) (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 10251853204016768) (.data 106240311837845)) (.data 450166308882)) (.branch 1 (.data 7982454443022983) (.data 35188935954194))) (.branch 3 (.branch 2 (.branch 1 (.data 12486852641015455) (.data 668543066571271)) (.data 217479473594518)) (.branch 1 (.data 382552278400) (.data 3997828596630925)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 8453190649595917) (.data 10260891891501592)) (.data 27353346901642)) (.branch 1 (.data 14852754166366872) (.data 16366505566799617))) (.branch 2 (.branch 1 (.data 7322748246884374) (.data 1196268651269660)) (.branch 1 (.data 15204252953985024) (.data 16593969658316043))))) (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 17508625589209495) (.data 3997935142436864)) (.data 13550418114512768)) (.branch 1 (.data 446698078208) (.data 3949892467146779))) (.branch 3 (.branch 2 (.branch 1 (.data 28710585063689486) (.data 75594914497563)) (.data 774064239266688)) (.branch 1 (.data 6328788929495435) (.data 32676153314688)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 11259005523461523) (.data 8567406147044608)) (.data 343918411814)) (.branch 1 (.data 14261978209152) (.data 965839880204))) (.branch 2 (.branch 1 (.data 4076991800148896) (.data 1001023587079)) (.branch 1 (.data 8497028833658112) (.data 2815471374402455))))))) (.branch 38 (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 15319942780224420) (.data 6993138765793664)) (.data 6878853997789184)) (.branch 1 (.data 12957541894295063) (.data 16326098405244928))) (.branch 3 (.branch 2 (.branch 1 (.data 7344822767583240) (.data 15762942358536255)) (.data 120512265194779)) (.branch 1 (.data 7320239180336896) (.data 8577119229577890)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 600063873187840) (.data 33214974964893579)) (.data 3580019578684800)) (.branch 1 (.data 15292456337670912) (.data 12490662838536236))) (.branch 2 (.branch 1 (.data 7881368098834833) (.data 7445893012114459)) (.branch 1 (.data 6843365203132419) (.data 563946463642368))))) (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 24769798005071386) (.data 4609231663661984)) (.data 11881049678335745)) (.branch 1 (.data 176383184523) (.data 9728369426452))) (.branch 3 (.branch 2 (.branch 1 (.data 12984001547585302) (.data 673081263652864)) (.data 15327953680502926)) (.branch 1 (.data 17008242290854952) (.data 14641102206488208)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 30824192772749) (.data 7318365528020608)) (.data 11312256723714304)) (.branch 1 (.data 6803779603695232) (.data 7894907155236621))) (.branch 2 (.branch 1 (.data 14636738293367574) (.data 7411066780861824)) (.branch 1 (.data 11259859165497242) (.data 14073957432950801)))))) (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 7445894090014749) (.data 13035813885461895)) (.data 7318349522896768)) (.branch 1 (.data 4063801726996352) (.data 593744118153856))) (.branch 3 (.branch 2 (.branch 1 (.data 4743795790254) (.data 13612400670919310)) (.data 3030770784469901)) (.branch 1 (.data 4623345490509833) (.data 40441439786637)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 12983617416335116) (.data 6860952825970944)) (.data 10753224021858180)) (.branch 1 (.data 18014401749585408) (.data 98028352439702))) (.branch 2 (.branch 1 (.data 8080490638) (.data 517032138890)) (.branch 1 (.data 132499500207744) (.data 17451620401022136))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 17508903787347968) (.data 13528704615451021)) (.data 3941268434455946)) (.branch 1 (.data 15764591858778127) (.data 13647141855757191))) (.branch 2 (.branch 1 (.data 20830771237865737) (.data 17522274479374365)) (.branch 1 (.data 7437997282689207) (.data 5629953523895680)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 14676286844700161) (.data 11980622833059082)) (.data 1782143011340288)) (.branch 1 (.data 118754816034177) (.data 1751006679515289))) (.branch 2 (.branch 1 (.data 10701065672923414) (.data 53190529646606)) (.branch 1 (.data 155870325736093) (.data 8444833438253056))))))))) (.branch 151 (.branch 76 (.branch 38 (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 5638295713628170) (.data 7327146339124247)) (.data 15788987511737344)) (.branch 1 (.data 7490494735581220) (.data 14232078509933696))) (.branch 3 (.branch 2 (.branch 1 (.data 10155261245588992) (.data 7319280123133975)) (.data 119193995317142)) (.branch 1 (.data 8445286034703360) (.data 586531750797)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 12398097410117535) (.data 3030496453919872)) (.data 92668233466263)) (.branch 1 (.data 11351358314106251) (.data 6839997680795661))) (.branch 2 (.branch 1 (.data 228941105512583) (.data 44569532334096)) (.branch 1 (.data 14273511818) (.data 127958625255431))))) (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 3553544195) (.data 518896617473)) (.data 16418973073704579)) (.branch 1 (.data 26463561272837632) (.data 15200716880808711))) (.branch 3 (.branch 2 (.branch 1 (.data 615967319396109) (.data 18578040248403229)) (.data 15306514548147200)) (.branch 1 (.data 7318796339514389) (.data 7319208461343629)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 8444388619323014) (.data 11821950110271125)) (.data 74835533237763)) (.branch 1 (.data 2872371323079553) (.data 7353671241547781))) (.branch 2 (.branch 1 (.data 66418985207452) (.data 4579983204812423)) (.branch 1 (.data 1034290384266) (.data 7881818771521549)))))) (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 7416034157986701) (.data 4077545850947730)) (.data 3505451698899463)) (.branch 1 (.data 2493698319828224) (.data 7460090833747968))) (.branch 3 (.branch 2 (.branch 1 (.data 9680100383557888) (.data 14698271572231847)) (.data 17452479348592512)) (.branch 1 (.data 43985875879961) (.data 96862277206036)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 31030335507332) (.data 7406489639583768)) (.data 5630530372878369)) (.branch 1 (.data 563949617938450) (.data 6755399472874011))) (.branch 2 (.branch 1 (.data 448287540868) (.data 18076658405933068)) (.branch 1 (.data 10190519116236315) (.data 118752633405447))))) (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 31010832140191548) (.data 4024247737631260)) (.data 14751425955629843)) (.branch 1 (.data 8708613182898181) (.data 70816494731275))) (.branch 3 (.branch 2 (.branch 1 (.data 1688851751898241) (.data 26395019494675)) (.data 53360697198122)) (.branch 1 (.data 4613557817803008) (.data 15257376078692352)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 17592226054144) (.data 7319277375899008)) (.data 119062455861261)) (.branch 1 (.data 9628323466954783) (.data 5066557929769489))) (.branch 2 (.branch 1 (.data 2982) (.data 9571768163682304)) (.branch 1 (.data 2253177812422533) (.data 6756158337827227))))))) (.branch 38 (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 14074030961707291) (.data 83883395646104)) (.data 5678187283482624)) (.branch 1 (.data 7350166512615425) (.data 137341264103040))) (.branch 3 (.branch 2 (.branch 1 (.data 7429365744910365) (.data 1125906649187987)) (.data 15200335958589456)) (.branch 1 (.data 4504472313302427) (.data 248034623633)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 3593930694297748) (.data 136346437945871)) (.data 5327640610187)) (.branch 1 (.data 9614129742907044) (.data 16453538674638848))) (.branch 2 (.branch 1 (.data 14746856131264515) (.data 9073446200067850)) (.branch 1 (.data 97173366637185) (.data 15257065253882013))))) (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 6285201470752256) (.data 2306439316062235)) (.data 3941096379908096)) (.branch 1 (.data 8804161144320) (.data 7375523999400460))) (.branch 3 (.branch 2 (.branch 1 (.data 17003302273337992) (.data 17482245405414938)) (.data 9056162436055040)) (.branch 1 (.data 966394907919) (.data 110057520301312)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 603460084960012) (.data 13511388903612290)) (.data 10195332459855874)) (.branch 1 (.data 3940650540584068) (.data 15201716232260125))) (.branch 2 (.branch 1 (.data 2251804410646936) (.data 20834233574883338)) (.branch 1 (.data 128476967338140) (.data 15762598748389398)))))) (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 13613033072885760) (.data 9284661121384448)) (.data 5665548935366784)) (.branch 1 (.data 5678224338060936) (.data 10726904185405442))) (.branch 3 (.branch 2 (.branch 1 (.data 7328151852367873) (.data 1183866664519349)) (.data 4398046512768)) (.branch 1 (.data 929617150848) (.data 2067490324505)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 44085706704062) (.data 48522699231150)) (.data 28147497702589312)) (.branch 1 (.data 7881299362729100) (.data 5700801674610048))) (.branch 2 (.branch 1 (.data 7882230882140160) (.data 35596693374336)) (.branch 1 (.data 46415872) (.data 9816612478320640))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 15789885976151689) (.data 2841627404091446)) (.data 10247448385929739)) (.branch 1 (.data 61578844045966) (.data 2947343997681664))) (.branch 2 (.branch 1 (.data 9095606862072832) (.data 4218175965303808)) (.branch 1 (.data 7318727351602193) (.data 123319810867330)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 6193002733306624) (.data 36188886925317)) (.data 62053687495430)) (.branch 1 (.data 1733181976183810) (.data 8515239769392390))) (.branch 2 (.branch 1 (.data 1688849910782848) (.data 5638986102587398)) (.branch 1 (.data 5084141767622667) (.data 6439050948904576)))))))) (.branch 76 (.branch 38 (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 12385077503887232) (.data 1689231365881856)) (.data 13005856488869003)) (.branch 1 (.data 446699733901) (.data 9570150602981376))) (.branch 3 (.branch 2 (.branch 1 (.data 2252489961588508) (.data 7344909493210925)) (.data 3435836398029568)) (.branch 1 (.data 16941282677130893) (.data 4503668369981463)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 7367109952884352) (.data 14135329808353564)) (.data 10780066729068165)) (.branch 1 (.data 87966603023104) (.data 4521642038396160))) (.branch 2 (.branch 1 (.data 9043315903169805) (.data 110402717354261)) (.branch 1 (.data 206183598477) (.data 3514044843556864))))) (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 7362643992117271) (.data 7318838532999567)) (.data 35465847627648921)) (.branch 1 (.data 9571076977904919) (.data 4055686078317696))) (.branch 3 (.branch 2 (.branch 1 (.data 13541588190035981) (.data 1341967748506)) (.data 9112578558721)) (.branch 1 (.data 48628697661440) (.data 5818616644059913)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 687194767370) (.data 10775214000457879)) (.data 83562942908300)) (.branch 1 (.data 453440405522) (.data 74772442824986))) (.branch 2 (.branch 1 (.data 3444701235512322) (.data 15296511017877522)) (.branch 1 (.data 7371126001157632) (.data 16339609315591709)))))) (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 12565631199085839) (.data 127546614320558)) (.data 14698274930180112)) (.branch 1 (.data 5682723358705152) (.data 19250698965237760))) (.branch 3 (.branch 2 (.branch 1 (.data 5185575204965133) (.data 571746379892736)) (.data 8470637641418378)) (.branch 1 (.data 5652082203870477) (.data 4557273854840713)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 10736424762474496) (.data 16457496514283136)) (.data 2318320327985302)) (.branch 1 (.data 207544649740) (.data 6812575960401536))) (.branch 2 (.branch 1 (.data 4615303141212175) (.data 14210337158988175)) (.branch 1 (.data 15230642864262300) (.data 14681022927159296))))) (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 101412541499776) (.data 4569845206284)) (.data 28272228667999493)) (.branch 1 (.data 26582175390367770) (.data 3390896565485586))) (.branch 3 (.branch 2 (.branch 1 (.data 11264947866569741) (.data 2815714578859264)) (.data 180325011883035)) (.branch 1 (.data 58109621960732) (.data 10269455028323585)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 22952305459207) (.data 12947986424269184)) (.data 57182160683671)) (.branch 1 (.data 15200240374236416) (.data 2817))) (.branch 2 (.branch 1 (.data 16378393983684370) (.data 22301124952064)) (.branch 1 (.data 6755405915341577) (.data 15200101181949214))))))) (.branch 38 (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 5661324436570121) (.data 242137388056576)) (.data 15239231225987074)) (.branch 1 (.data 5629499926774656) (.data 10811188636237832))) (.branch 3 (.branch 2 (.branch 1 (.data 10300241596072832) (.data 7318521730368000)) (.data 563610583832845)) (.branch 1 (.data 7318365509160342) (.data 31552977242133)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 5159883378868237) (.data 52955118272665)) (.data 15199651179675648)) (.branch 1 (.data 61573463113738) (.data 33768323))) (.branch 2 (.branch 1 (.data 5709258754824340) (.data 9068983433218313)) (.branch 1 (.data 12433865633614212) (.data 110403504144413))))) (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 14113335876403229) (.data 98942976)) (.data 228871827996688)) (.branch 1 (.data 1707200148094979) (.data 7377138906826764))) (.branch 3 (.branch 2 (.branch 1 (.data 193517852821011) (.data 7882610164367884)) (.data 598138396229769)) (.branch 1 (.data 9065270467854377) (.data 2252555727932173)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 16326409807265812) (.data 3941382790545425)) (.data 3378668787206663)) (.branch 1 (.data 123868778024842) (.data 13511318852292247))) (.branch 2 (.branch 1 (.data 6834568841658381) (.data 8444493072254239)) (.branch 1 (.data 92908743246105) (.data 5673483009131662)))))) (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 9570149208162316) (.data 128306026381848)) (.data 27586200474861963)) (.branch 1 (.data 22733518253803547) (.data 12384947060899855))) (.branch 3 (.branch 2 (.branch 1 (.data 13550627724838784) (.data 10133992573665945)) (.data 3378050029305856)) (.branch 1 (.data 5713078270329600) (.data 15816165798674444)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 83847481969408) (.data 6755780640670480)) (.data 7362758574080896)) (.branch 1 (.data 8868392846385) (.data 70925748112775))) (.branch 2 (.branch 1 (.data 9645756006848664) (.data 6267807929257098)) (.branch 1 (.data 48619092840960) (.data 105557411233796))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 145150030824077) (.data 3377706750182285)) (.data 282112)) (.branch 1 (.data 5696061624634766) (.data 101601786413056))) (.branch 2 (.branch 1 (.data 23745056349570705) (.data 101948845988992)) (.branch 1 (.data 224302813184793) (.data 7019170432)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 10216662620233491) (.data 6192968373765519)) (.data 414757947423)) (.branch 1 (.data 14092137522007936) (.data 131942219513887))) (.branch 2 (.branch 1 (.data 62819303456925) (.data 1657347981325)) (.branch 1 (.data 58241962738944) (.data 36031168512))))))))))
def hint5 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab5 (0 + ((h*3448340192+1764587455)%4294967291)%1610)) ^^^ (grab tab5 (1610 + ((h*228112455+2176441202)%4294967291)%1610)) ^^^ (grab tab5 (3220 + ((h*1100489572+3867963966)%4294967291)%1610))) 0
def bank5 : Cache := (.node [56, 68, 146, 484, 65319, 65481] 0 (.node [16, 186, 292, 448, 65103, 65319, 65481] 0 (.node [4, 80, 186, 292, 448, 65031, 65097] 0 (.node [4, 56, 80, 146, 292, 65031, 65481] 0 (.node [4, 16, 64, 186, 448, 65097, 65319] 0 (.node [4, 16, 64, 186, 292, 65031, 65481] 0 (.node [4, 16, 56, 64, 146, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 64, 146, 186, 65319, 65481] 0 (.node [4, 16, 186, 448, 65097, 65319, 65481] 0 .leaf .leaf) .leaf)) (.node [4, 56, 186, 466, 65097, 65319, 65481] 0 (.node [4, 56, 146, 466, 65145, 65319, 65481] 0 (.node [4, 56, 80, 146, 448, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [4, 56, 466, 65097, 65447] 0 .leaf .leaf))) (.node [16, 56, 68, 146, 292, 65031, 65481] 0 (.node [4, 186, 292, 466, 65031, 65145, 65481] 0 (.node [4, 146, 448, 65145, 65327] 0 (.node [4, 146, 186, 448, 65145, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [4, 186, 448, 466, 65097, 65145, 65319] 0 .leaf .leaf)) (.node [16, 64, 186, 292, 65031, 65319, 65481] 0 (.node [16, 56, 146, 484, 65103, 65319, 65481] 0 (.node [16, 56, 68, 146, 448, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [16, 68, 186, 292, 448, 65031, 65097] 0 .leaf .leaf)))) (.node [20, 186, 316, 448, 65097, 65175, 65319] 0 (.node [20, 56, 64, 146, 292, 65031, 65481] 0 (.node [16, 186, 484, 65031, 65097, 65319, 65481] 0 (.node [16, 186, 448, 484, 65097, 65103, 65319] 0 (.node [16, 186, 292, 484, 65031, 65103, 65481] 0 .leaf .leaf) .leaf) (.node [16, 442, 484, 65031, 65097] 0 (.node [16, 292, 448, 65103, 65211] 0 .leaf .leaf) .leaf)) (.node [20, 64, 186, 292, 448, 65031, 65097] 0 (.node [20, 56, 146, 448, 65097, 65319, 65481] 0 (.node [20, 56, 64, 146, 448, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [20, 186, 292, 448, 65031, 65097, 65481] 0 .leaf .leaf))) (.node [56, 64, 186, 292, 65175, 65319, 65481] 0 (.node [20, 186, 448, 65097, 65319] 0 (.node [20, 186, 448, 65097, 65175, 65319] 0 (.node [20, 186, 316, 448, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [56, 64, 146, 316, 65175, 65319, 65481] 0 .leaf .leaf)) (.node [56, 68, 146, 186, 448, 65097, 65319] 0 (.node [56, 68, 146, 186, 292, 65031, 65481] 0 (.node [56, 64, 292, 65175, 65483] 0 .leaf .leaf) .leaf) (.node [56, 68, 146, 484, 65103, 65319, 65481] 0 .leaf .leaf))))) (.node [80, 186, 292, 65031, 65145, 65481] 0 (.node [56, 292, 466, 65145, 65175, 65319, 65481] 0 (.node [56, 146, 316, 484, 65103, 65175, 65481] 0 (.node [56, 80, 146, 292, 65031, 65319, 65481] 0 (.node [56, 68, 146, 65319, 65481] 0 (.node [56, 68, 146, 65103, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 186, 484, 65103, 65319, 65481] 0 (.node [56, 84, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 186, 466, 484, 65097, 65103, 65319] 0 (.node [56, 186, 292, 484, 65103, 65175, 65481] 0 (.node [56, 146, 466, 484, 65103, 65145, 65319] 0 .leaf .leaf) .leaf) (.node [56, 292, 466, 484, 65103, 65145, 65175] 0 .leaf .leaf))) (.node [64, 186, 292, 316, 65031, 65175, 65481] 0 (.node [64, 146, 186, 316, 65031, 65319, 65481] 0 (.node [56, 316, 466, 65097, 65175, 65319, 65481] 0 (.node [56, 316, 466, 484, 65097, 65103, 65175] 0 .leaf .leaf) .leaf) (.node [64, 146, 316, 65031, 65513] 0 .leaf .leaf)) (.node [80, 186, 292, 466, 65031, 65145, 65481] 0 (.node [80, 186, 292, 448, 65031, 65097, 65319] 0 (.node [64, 186, 316, 448, 65097, 65175, 65319] 0 .leaf .leaf) .leaf) (.node [80, 186, 292, 466, 65031, 65481] 0 .leaf .leaf)))) (.node [186, 292, 466, 484, 65031, 65103, 65145] 0 (.node [146, 316, 448, 65145, 65175, 65319, 65481] 0 (.node [146, 186, 448, 484, 65103, 65145, 65319] 0 (.node [146, 186, 316, 484, 65031, 65103, 65481] 0 (.node [80, 186, 292, 65031, 65481] 0 .leaf .leaf) .leaf) (.node [146, 316, 448, 484, 65103, 65145, 65175] 0 .leaf .leaf)) (.node [186, 292, 316, 448, 65103, 65175, 65481] 0 (.node [146, 316, 466, 65031, 65145, 65319, 65481] 0 (.node [146, 316, 466, 484, 65031, 65103, 65145] 0 .leaf .leaf) .leaf) (.node [186, 292, 448, 466, 65103, 65145, 65319] 0 .leaf .leaf))) (.node [186, 466, 484, 65031, 65097, 65145, 65319] 0 (.node [186, 316, 448, 65097, 65175, 65319, 65481] 0 (.node [186, 316, 448, 484, 65097, 65103, 65175] 0 (.node [186, 292, 466, 65031, 65145, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [186, 316, 484, 65031, 65097, 65175, 65481] 0 .leaf .leaf)) (.node [316, 448, 466, 65097, 65145, 65175, 65319] 0 (.node [292, 316, 466, 65031, 65145, 65175, 65481] 0 (.node [292, 316, 448, 466, 65103, 65145, 65175] 0 .leaf .leaf) .leaf) (.node [316, 466, 484, 65031, 65097, 65145, 65175] 0 .leaf .leaf))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit5 : bank5.inspect (pricedAudit minorT minorPairs 4 bank4 hint4)=true := by decide +kernel
theorem safe5 : knownSafe minorT 5 bank5 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ _ safe4 audit5
def tab6 : Blob := (.branch 770 (.branch 385 (.branch 193 (.branch 97 (.branch 49 (.branch 25 (.branch 13 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 4059403372416523) (.data 5097341602234391)) (.branch 1 (.data 2815510513405200) (.data 12456129947094799))) (.branch 2 (.branch 1 (.data 12482243633446934) (.data 12948199801503744)) (.data 15296414108549142))) (.branch 3 (.branch 2 (.branch 1 (.data 15327814056625821) (.data 97549996379008)) (.data 9570149208262021)) (.branch 2 (.branch 1 (.data 3405091694446208) (.data 5660354636349445)) (.data 796180007058)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 343654006798) (.data 9077569882161178)) (.data 4601118229268105)) (.branch 2 (.branch 1 (.data 725071629722) (.data 4627397764825088)) (.data 7380849758569485))) (.branch 3 (.branch 2 (.branch 1 (.data 14636703126243841) (.data 12499970869628544)) (.data 15877882916275840)) (.branch 2 (.branch 1 (.data 11360707431925147) (.data 16946223015789847)) (.data 14694772709392386))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 6250519067051027) (.data 6245783057729049)) (.data 826259442048)) (.branch 2 (.branch 1 (.data 7350134302377216) (.data 14192496137751045)) (.data 15283798184919424))) (.branch 3 (.branch 2 (.branch 1 (.data 12953005318261531) (.data 6755954072961039)) (.data 13200097543834)) (.branch 2 (.branch 1 (.data 1768022214017037) (.data 57181852403329)) (.data 4077441746321436)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7415106420098708) (.data 5132522971237760)) (.data 44014852458371)) (.branch 2 (.branch 1 (.data 97512937848854) (.data 15239238440189968)) (.data 16325998279101838))) (.branch 3 (.branch 2 (.branch 1 (.data 1065151892227) (.data 12979634694326400)) (.data 6831714031028998)) (.branch 2 (.branch 1 (.data 5718223092039706) (.data 15248851917520908)) (.data 6769418270935808)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12394451037146774) (.data 15248784804381440)) (.data 638753978714752)) (.branch 2 (.branch 1 (.data 11940696302813713) (.data 118754771993600)) (.data 5155036956685))) (.branch 3 (.branch 2 (.branch 1 (.data 16889399245819162) (.data 620473255723030)) (.data 756218365080)) (.branch 2 (.branch 1 (.data 7358415819359249) (.data 1200669388457751)) (.data 927761612806)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 15318403277751296) (.data 3474461307404301)) (.data 7375904909412352)) (.branch 2 (.branch 1 (.data 57174604909342) (.data 4403709182848)) (.data 6193004108844429))) (.branch 3 (.branch 2 (.branch 1 (.data 30820685317376) (.data 448841172874)) (.data 12504608331005974)) (.branch 2 (.branch 1 (.data 16888983145416581) (.data 10705092751654938)) (.data 74770012096021))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7420160789137048) (.data 43983749285505)) (.data 75598680557966)) (.branch 2 (.branch 1 (.data 52987047382796) (.data 607274081193344)) (.data 12455340759056414))) (.branch 3 (.branch 2 (.branch 1 (.data 1033533409920) (.data 57182177509911)) (.data 16432063838571274)) (.branch 2 (.branch 1 (.data 12389297042753166) (.data 16888502138799744)) (.data 482932162572)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7415113669673229) (.data 12438537247196804)) (.data 15292257399734413)) (.branch 2 (.branch 1 (.data 136826430328603) (.data 12495401011643776)) (.data 12434170842447872))) (.branch 3 (.branch 2 (.branch 1 (.data 31542296446870) (.data 4069086644617495)) (.data 9570566920994827)) (.branch 2 (.branch 1 (.data 96762979190941) (.data 12411634362812032)) (.data 8053229073))))))) (.branch 48 (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 48413194341253) (.data 13612408950326914)) (.data 14201745087479808)) (.branch 2 (.branch 1 (.data 3505318795739157) (.data 7978751931449344)) (.data 2291384916754432))) (.branch 3 (.branch 2 (.branch 1 (.data 13085116102836234) (.data 15785518801535872)) (.data 15256823349495437)) (.branch 2 (.branch 1 (.data 3940649676555904) (.data 57175682796955)) (.data 14091347195593500)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 1175179019419648) (.data 7354014830168455)) (.data 114352726214288)) (.branch 2 (.branch 1 (.data 11378263385456664) (.data 2889516558076288)) (.data 5643662514372992))) (.branch 3 (.branch 2 (.branch 1 (.data 48722109367702) (.data 15199655768098078)) (.data 61573993415435)) (.branch 2 (.branch 1 (.data 7929683765595291) (.data 13000628183876502)) (.data 12421014635939468))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 563265948091787) (.data 2911508401393293)) (.data 722674386573)) (.branch 2 (.branch 1 (.data 3967250063409152) (.data 49069204439068)) (.data 615975374524304))) (.branch 3 (.branch 2 (.branch 1 (.data 12384906250289163) (.data 10134136933056513)) (.data 7367525964972160)) (.branch 2 (.branch 1 (.data 1161774212677641) (.data 43988839038977)) (.data 15226483734020110)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12385312902742019) (.data 7318352898818972)) (.data 12433689812519040)) (.branch 2 (.branch 1 (.data 12385352899724811) (.data 57586940480640)) (.data 57453834357760))) (.branch 3 (.branch 2 (.branch 1 (.data 7415560654916864) (.data 5629506782396573)) (.data 4604755254968342)) (.branch 2 (.branch 1 (.data 96758096987276) (.data 17561399744383744)) (.data 15230785657537561)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 4617930752) (.data 10697051211940617)) (.data 9666912139560598)) (.branch 2 (.branch 1 (.data 962072675968) (.data 12412283686748438)) (.data 549770545293))) (.branch 3 (.branch 2 (.branch 1 (.data 7424697644187655) (.data 10788620172527005)) (.data 15820288727973888)) (.branch 2 (.branch 1 (.data 15296852467417110) (.data 9627329225556122)) (.data 48866527284608)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 17566244452583103) (.data 10696434097720710)) (.data 43980500847386)) (.branch 2 (.branch 1 (.data 1241181940041369) (.data 446718545152)) (.data 37849726976))) (.branch 3 (.branch 2 (.branch 1 (.data 119746406122132) (.data 211548507414)) (.data 127550865276941)) (.branch 2 (.branch 1 (.data 563093297954841) (.data 16383032512973723)) (.data 5740385120878608))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7353987462332416) (.data 14755624021999646)) (.data 4073351561727380)) (.branch 2 (.branch 1 (.data 11374275991011344) (.data 15859975543080341)) (.data 11259006358144645))) (.branch 3 (.branch 2 (.branch 1 (.data 3378531620882444) (.data 7416110366330394)) (.data 17526222114456086)) (.branch 2 (.branch 1 (.data 30791740686364) (.data 4600806334529536)) (.data 15200578393083264)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 52919125065734) (.data 9038779640168591)) (.data 1184112614458010)) (.branch 2 (.branch 1 (.data 15200098640415902) (.data 97684736626061)) (.data 3502247190))) (.branch 3 (.branch 2 (.branch 1 (.data 123523259795328) (.data 3497202947197952)) (.data 3377703264800000)) (.branch 2 (.branch 1 (.data 2886086758156928) (.data 15815375281571995)) (.data 27184781590544)))))))) (.branch 96 (.branch 48 (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 15820158264262684) (.data 74808692244493)) (.data 7318452511441815)) (.branch 2 (.branch 1 (.data 13062479995422746) (.data 7432701319579136)) (.data 16946024052540051))) (.branch 3 (.branch 2 (.branch 1 (.data 118959365949969) (.data 378494107648)) (.data 118750800184588)) (.branch 2 (.branch 1 (.data 9571048494205568) (.data 4556723300026368)) (.data 377982289544)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 1126350117307165) (.data 15200543974621192)) (.data 73056404742)) (.branch 2 (.branch 1 (.data 3998175159550343) (.data 15851353396282134)) (.data 123145310913409))) (.branch 3 (.branch 2 (.branch 1 (.data 12385826713554304) (.data 49306273238283)) (.data 5730662657474560)) (.branch 2 (.branch 1 (.data 620130753447446) (.data 6250520667145358)) (.data 14645942909505307))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 1227913970141585) (.data 2841722698596487)) (.data 7446241764360991)) (.branch 2 (.branch 1 (.data 10749068339167360) (.data 6755674359253387)) (.data 9104857984286742))) (.branch 3 (.branch 2 (.branch 1 (.data 14166113717846028) (.data 450166588319)) (.data 7402606452277773)) (.branch 2 (.branch 1 (.data 71330877670797) (.data 9213914420396032)) (.data 6755400542355469)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 11356685192922512) (.data 4503985906339724)) (.data 14650106894614558)) (.branch 2 (.branch 1 (.data 2349106603231110) (.data 9570595901702171)) (.data 3967691071160339))) (.branch 3 (.branch 2 (.branch 1 (.data 14689647146108176) (.data 8444252304854805)) (.data 858993512080)) (.branch 2 (.branch 1 (.data 49141459862541) (.data 7912670091217672)) (.data 3940652407014809)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 97581661176973) (.data 14751529034579968)) (.data 14020144889856)) (.branch 2 (.branch 1 (.data 2872030999741210) (.data 12978879295937691)) (.data 12385586224565120))) (.branch 3 (.branch 2 (.branch 1 (.data 2872340214285207) (.data 13054164143705498)) (.data 4073037752387733)) (.branch 2 (.branch 1 (.data 6192450615903114) (.data 7318796077646092)) (.data 7388826318311313)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 15244697872285707) (.data 15323553494893441)) (.data 13005786967969549)) (.branch 2 (.branch 1 (.data 16998454924904343) (.data 3997828332766592)) (.data 15252940726045324))) (.branch 3 (.branch 2 (.branch 1 (.data 17451453159312150) (.data 4504458677456148)) (.data 11329367869589274)) (.branch 2 (.branch 1 (.data 15200095419189901) (.data 5762403029958788)) (.data 4604754697568280))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 9073172397850644) (.data 7375908935778304)) (.data 15763392516066048)) (.branch 2 (.branch 1 (.data 7319242747774080) (.data 16325548649432342)) (.data 17548486102992409))) (.branch 3 (.branch 2 (.branch 1 (.data 14074195528908819) (.data 15221644937625613)) (.data 11258999081143044)) (.branch 2 (.branch 1 (.data 123150448951317) (.data 419564618142)) (.data 31198675995659)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 16325998815479437) (.data 123145302527887)) (.data 2252212178993152)) (.branch 2 (.branch 1 (.data 119511223486080) (.data 7942873878594843)) (.data 119643876835456))) (.branch 3 (.branch 2 (.branch 1 (.data 3941096398784896) (.data 7375663373747714)) (.data 6790933341373831)) (.branch 2 (.branch 1 (.data 2252390925811712) (.data 7353987705847808)) (.data 2384194108031000))))))) (.branch 48 (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 962129300224) (.data 12438022083989015)) (.data 15820227493234304)) (.branch 2 (.branch 1 (.data 12442073623954692) (.data 12468805486085378)) (.data 9007649456980736))) (.branch 3 (.branch 2 (.branch 1 (.data 10142141724491793) (.data 5066554733838347)) (.data 9007205196350861)) (.branch 2 (.branch 1 (.data 15864686637481996) (.data 5097682196515084)) (.data 3949551845113862)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 4055449854805655) (.data 759962061568)) (.data 11865930875569309)) (.branch 2 (.branch 1 (.data 13044609469238284) (.data 13023375148876438)) (.data 15314004983693451))) (.branch 3 (.branch 2 (.branch 1 (.data 57179168475914) (.data 5629506836499200)) (.data 75522742894605)) (.branch 2 (.branch 1 (.data 8545612677070879) (.data 3967794672700800)) (.data 13076354350468235))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 88928963022090) (.data 115179532698387)) (.data 14668072225325595)) (.branch 2 (.branch 1 (.data 5176951233154587) (.data 96757560118414)) (.data 12451900509128320))) (.branch 3 (.branch 2 (.branch 1 (.data 4548480966231199) (.data 8555093874081814)) (.data 119022161334043)) (.branch 2 (.branch 1 (.data 7375528579599373) (.data 12468915783583377)) (.data 15309599942918170)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 5704715740596352) (.data 114728563228682)) (.data 15199654436159508)) (.branch 2 (.branch 1 (.data 240581529487) (.data 43983955050509)) (.data 1183594248667652))) (.branch 3 (.branch 2 (.branch 1 (.data 15261840412344351) (.data 7441977675484058)) (.data 7323337730557581)) (.branch 2 (.branch 1 (.data 6830647310073856) (.data 312763451035)) (.data 30820725362176)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 13054298082527126) (.data 1746029091261824)) (.data 3945050182910494)) (.branch 2 (.branch 1 (.data 11374104192320666) (.data 6764199856555279)) (.data 13075392338542622))) (.branch 3 (.branch 2 (.branch 1 (.data 2251805451209988) (.data 6254097086922752)) (.data 12469426897027072)) (.branch 2 (.branch 1 (.data 15318399515446016) (.data 724239057045)) (.data 9623716891852813)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7385289421324301) (.data 136893020979224)) (.data 17456470983905179)) (.branch 2 (.branch 1 (.data 3378283888789137) (.data 97554322820493)) (.data 563912294580378))) (.branch 3 (.branch 2 (.branch 1 (.data 567729474422408) (.data 70821622058240)) (.data 13616668511158284)) (.branch 2 (.branch 1 (.data 10243290842598153) (.data 7393911882727431)) (.data 315145715715))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 58067957956608) (.data 1825192523710854)) (.data 9570149229134742)) (.branch 2 (.branch 1 (.data 1126277891231001) (.data 83566419724058)) (.data 101333849935374))) (.branch 3 (.branch 2 (.branch 1 (.data 13585565673160704) (.data 15841904193437703)) (.data 6756327202668547)) (.branch 2 (.branch 1 (.data 450166702976) (.data 15199648792707086)) (.data 115071301091329)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 123150442531712) (.data 15213297074964096)) (.data 15244453841324826)) (.branch 2 (.branch 1 (.data 6250076970598413) (.data 15231092466386570)) (.data 7437131010080790))) (.branch 3 (.branch 2 (.branch 1 (.data 12420538112673333) (.data 12974657351189252)) (.data 638479411396608)) (.branch 2 (.branch 1 (.data 11879129589025046) (.data 4814451082911)) (.data 607688526610444))))))))) (.branch 193 (.branch 97 (.branch 49 (.branch 25 (.branch 13 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 6193040045853312) (.data 118750209032589)) (.branch 1 (.data 14265273603) (.data 4401536172032))) (.branch 2 (.branch 1 (.data 12384902526124438) (.data 7331955878215688)) (.data 14131679358992393))) (.branch 3 (.branch 2 (.branch 1 (.data 8445045512341262) (.data 57621281244061)) (.data 127550328422400)) (.branch 2 (.branch 1 (.data 8480223959973896) (.data 349559803264)) (.data 15257031162413068)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 96757069678491) (.data 40340268728320)) (.data 15305373665987341)) (.branch 2 (.branch 1 (.data 15789882800800282) (.data 7438060350342528)) (.data 518089232128))) (.branch 3 (.branch 2 (.branch 1 (.data 10252300073307527) (.data 13640870756352)) (.data 580912777)) (.branch 2 (.branch 1 (.data 12429159743717504) (.data 114352698953242)) (.data 14734008298538005))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 9064374396765837) (.data 5198496881704982)) (.data 16985675216012563)) (.branch 2 (.branch 1 (.data 12446715682701324) (.data 5066549580795520)) (.data 52776558414848))) (.branch 3 (.branch 2 (.branch 1 (.data 118747255900943) (.data 1165482352871809)) (.data 16396364124963089)) (.branch 2 (.branch 1 (.data 14074746100828186) (.data 119095708581899)) (.data 2846022271405312)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 828949941645) (.data 13032207992161536)) (.data 6782478431882524)) (.branch 2 (.branch 1 (.data 7401912333223582) (.data 9570905403869312)) (.data 7380884175355908))) (.branch 3 (.branch 2 (.branch 1 (.data 14724900264608774) (.data 16915161786876559)) (.data 6887547800551431)) (.branch 2 (.branch 1 (.data 10156021134034560) (.data 96760292806144)) (.data 11308447075581974)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7363257583503744) (.data 136339442175620)) (.data 272682373761425)) (.branch 2 (.branch 1 (.data 123866878215439) (.data 14637494219998976)) (.data 4600776513241110))) (.branch 3 (.branch 2 (.branch 1 (.data 7416036070785042) (.data 10775488838942720)) (.data 2508416)) (.branch 2 (.branch 1 (.data 12500278991604992) (.data 12948164072130713)) (.data 1610763008)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 30787936699927) (.data 5629499572178331)) (.data 58067981257226)) (.branch 2 (.branch 1 (.data 8449376150097559) (.data 97066273800832)) (.data 9007649444070528))) (.branch 3 (.branch 2 (.branch 1 (.data 16888807840419225) (.data 6271723892640520)) (.data 11259378126913536)) (.branch 2 (.branch 1 (.data 12499632374697861) (.data 56819712)) (.data 106453717437838))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 14637592142434061) (.data 7956964072328589)) (.data 10133099738300416)) (.branch 2 (.branch 1 (.data 3971882703651968) (.data 5123727731720320)) (.data 124073072033803))) (.branch 3 (.branch 2 (.branch 1 (.data 563506701518223) (.data 7424421143005952)) (.data 3972058232932359)) (.branch 2 (.branch 1 (.data 13080238611663644) (.data 1689473213923456)) (.data 9078020887773197)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12961733753110661) (.data 8571796154748301)) (.data 9689858557611008)) (.branch 2 (.branch 1 (.data 57178153025546) (.data 4561155974809346)) (.data 21991094781842))) (.branch 3 (.branch 2 (.branch 1 (.data 7323201365494685) (.data 9614133756610944)) (.data 96757048706691)) (.branch 2 (.branch 1 (.data 6246153815704988) (.data 6795359871696905)) (.data 7357935359558016))))))) (.branch 48 (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 57215176196114) (.data 75044906912798)) (.data 13608006113559437)) (.branch 2 (.branch 1 (.data 6755647763155712) (.data 49168806856331)) (.data 10819957611250944))) (.branch 3 (.branch 2 (.branch 1 (.data 446737515776) (.data 11351529896510751)) (.data 97689077288726)) (.branch 2 (.branch 1 (.data 2815754011609600) (.data 97515087249805)) (.data 6755399468337668)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 27283247075200) (.data 584161869824)) (.data 12385249870954522)) (.branch 2 (.branch 1 (.data 7318800634480157) (.data 17003542285929984)) (.data 12399058731666176))) (.branch 3 (.branch 2 (.branch 1 (.data 7340587392961291) (.data 3466042097860615)) (.data 15199688202600593)) (.branch 2 (.branch 1 (.data 757537865740) (.data 7420157326983181)) (.data 57388011094145))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 620470839808640) (.data 11870842938249108)) (.data 11923350515354909)) (.branch 2 (.branch 1 (.data 12385658425429632) (.data 659713211498523)) (.data 10159762377424896))) (.branch 3 (.branch 2 (.branch 1 (.data 5709007981381273) (.data 5643455762382998)) (.data 57931324555399)) (.branch 2 (.branch 1 (.data 12503652184886021) (.data 7419985500569612)) (.data 11909913441734041)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 378494058499) (.data 927773755021)) (.data 962878210058)) (.branch 2 (.branch 1 (.data 6284810356000411) (.data 7375561337160337)) (.data 7433145282497287))) (.branch 3 (.branch 2 (.branch 1 (.data 58208398017290) (.data 6799899370719232)) (.data 760003907206)) (.branch 2 (.branch 1 (.data 9571042601372544) (.data 62474376284319)) (.data 12394078958354442)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 26393648237569) (.data 8563170807383680)) (.data 14760878373666816)) (.branch 2 (.branch 1 (.data 12499255491038605) (.data 12384904635483521)) (.data 28148431317058970))) (.branch 3 (.branch 2 (.branch 1 (.data 682492885470856) (.data 11368956136786067)) (.data 8484007043925888)) (.branch 2 (.branch 1 (.data 114357006714387) (.data 13005023594170139)) (.data 9627873575227281)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 6812814574354442) (.data 3377702440534031)) (.data 9627323850555392)) (.branch 2 (.branch 1 (.data 12412187882621441) (.data 1631883008)) (.data 12416101151408653))) (.branch 3 (.branch 2 (.branch 1 (.data 7318349678018560) (.data 15199655199754271)) (.data 6813539608168470)) (.branch 2 (.branch 1 (.data 2832623051309086) (.data 5673724307341312)) (.data 2379345041818385))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 6795745317617671) (.data 106377749989632)) (.data 2375116971593096)) (.branch 2 (.branch 1 (.data 866539292806) (.data 15244561527996447)) (.data 10819196082749440))) (.branch 3 (.branch 2 (.branch 1 (.data 31614490922496) (.data 7375627124686860)) (.data 2815540366312704)) (.branch 2 (.branch 1 (.data 446676599688) (.data 13049007488125697)) (.data 14636702278680595)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 17575349833436683) (.data 17007899786461197)) (.data 14074607835385220)) (.branch 2 (.branch 1 (.data 6755605599702423) (.data 79956249970589)) (.data 15200542123196813))) (.branch 3 (.branch 2 (.branch 1 (.data 14637008060153874) (.data 12389573535679771)) (.data 15793391207974422)) (.branch 2 (.branch 1 (.data 515423342483) (.data 7410708371652630)) (.data 11378536598209792)))))))) (.branch 96 (.branch 48 (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12384904885551106) (.data 9623200648888341)) (.data 2252144778594317)) (.branch 2 (.branch 1 (.data 75763242075030) (.data 7372191115478556)) (.data 14703293867524891))) (.branch 3 (.branch 2 (.branch 1 (.data 10696845601033110) (.data 16444302909507479)) (.data 13022621624961024)) (.branch 2 (.branch 1 (.data 119166080483328) (.data 14637557784956807)) (.data 92703400398208)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 2310146) (.data 2815511367041029)) (.data 70437528883100)) (.branch 2 (.branch 1 (.data 10815691903142806) (.data 17452204498013837)) (.data 2868111837496192))) (.branch 3 (.branch 2 (.branch 1 (.data 10696055853516804) (.data 3479579880998155)) (.data 2282586164903962)) (.branch 2 (.branch 1 (.data 3378118261851021) (.data 5154996236)) (.data 53537331544069))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7375836726427648) (.data 5141764698836352)) (.data 3500847707343616)) (.branch 2 (.branch 1 (.data 12460050754833792) (.data 9570877260005388)) (.data 75186638423825))) (.branch 3 (.branch 2 (.branch 1 (.data 15199751869991707) (.data 8541117509271567)) (.data 43985028516608)) (.branch 2 (.branch 1 (.data 17504264574205980) (.data 49409331249152)) (.data 6839305968502537)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 13511111077185920) (.data 15200102425923456)) (.data 7419504527363488)) (.branch 2 (.branch 1 (.data 10185875747438592) (.data 14637145755141640)) (.data 5629501425846429))) (.branch 3 (.branch 2 (.branch 1 (.data 96757076164608) (.data 12974237476555158)) (.data 9033595368767488)) (.branch 2 (.branch 1 (.data 40479857065984) (.data 7543507348)) (.data 7446305087424138)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 44915694551053) (.data 2815339811327248)) (.data 7379922333253656)) (.branch 2 (.branch 1 (.data 3496451829514637) (.data 4605033115242141)) (.data 2952790038))) (.branch 3 (.branch 2 (.branch 1 (.data 4562801752411526) (.data 101265933942808)) (.data 5332516899600)) (.branch 2 (.branch 1 (.data 10190311102251021) (.data 6760559624060939)) (.data 763967603735)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 16356609884376215) (.data 114352967667213)) (.data 15833379757277192)) (.branch 2 (.branch 1 (.data 695750369476609) (.data 12499248205988502)) (.data 9051184329755665))) (.branch 3 (.branch 2 (.branch 1 (.data 16405022724063232) (.data 5128126300815744)) (.data 15314759798751262)) (.branch 2 (.branch 1 (.data 7318355313016832) (.data 31202962571273)) (.data 142317374230))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12969841845601933) (.data 49168786031489)) (.data 44880007233536)) (.branch 2 (.branch 1 (.data 681807846572058) (.data 109954690220043)) (.data 5137571160247435))) (.branch 3 (.branch 2 (.branch 1 (.data 9007202501152384) (.data 11822883758427674)) (.data 5080637128050317)) (.branch 2 (.branch 1 (.data 1126695612448768) (.data 52776593850386)) (.data 15763533388498317)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 13066976031588743) (.data 57182953489421)) (.data 1065152086034)) (.branch 2 (.branch 1 (.data 2252148792410122) (.data 84046101087872)) (.data 13567977542860800))) (.branch 3 (.branch 2 (.branch 1 (.data 537067528) (.data 8501736119926784)) (.data 15837371457077779)) (.branch 2 (.branch 1 (.data 9570149265212447) (.data 10133208169448960)) (.data 2251805765616000))))))) (.branch 48 (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 3483836998860810) (.data 9627398437863431)) (.data 7938997179664013)) (.branch 2 (.branch 1 (.data 5757081846022282) (.data 14193118918410253)) (.data 7367694827749517))) (.branch 3 (.branch 2 (.branch 1 (.data 7437102824292365) (.data 567348052740608)) (.data 214245049728)) (.branch 2 (.branch 1 (.data 31032250564631) (.data 10133243638644766)) (.data 12978640683812354)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12947848951762314) (.data 11258999068427920)) (.data 7318352932372493)) (.branch 2 (.branch 1 (.data 109959272694659) (.data 567901302505499)) (.data 49306224676224))) (.branch 3 (.branch 2 (.branch 1 (.data 453987290517) (.data 7415112340408448)) (.data 8475483434090624)) (.branch 2 (.branch 1 (.data 2348937484897421) (.data 14680680342994944)) (.data 7939265604518022))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 118747302232085) (.data 7446823468105741)) (.data 7415423440076928)) (.branch 2 (.branch 1 (.data 7318352932372502) (.data 101161252621456)) (.data 6826561995180928))) (.branch 3 (.branch 2 (.branch 1 (.data 10767002002098304) (.data 1342408448)) (.data 9126015536447884)) (.branch 2 (.branch 1 (.data 8004616499661568) (.data 15253009420403073)) (.data 9627324137899266)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 5930781594) (.data 127550596859406)) (.data 12477811197905048)) (.branch 2 (.branch 1 (.data 446676929798) (.data 57760714620959)) (.data 12399020886478592))) (.branch 3 (.branch 2 (.branch 1 (.data 123149348163072) (.data 14689482622371968)) (.data 6808519930036364)) (.branch 2 (.branch 1 (.data 119612154842368) (.data 969343829253)) (.data 996700964751)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 9135607827824668) (.data 12384899516337547)) (.data 49313472316187)) (.branch 2 (.branch 1 (.data 10792986315326623) (.data 346550616089)) (.data 5124033423294486))) (.branch 3 (.branch 2 (.branch 1 (.data 12384903604142620) (.data 6223617316618243)) (.data 11259515311965056)) (.branch 2 (.branch 1 (.data 9118080009686272) (.data 1689227850940416)) (.data 4547580117666711)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 17561404882337792) (.data 12389301362886272)) (.data 6192450050115989)) (.branch 2 (.branch 1 (.data 6219288507793438) (.data 12384907028549250)) (.data 27353900157460))) (.branch 3 (.branch 2 (.branch 1 (.data 3474461086973952) (.data 6267731706331136)) (.data 7366730590666752)) (.branch 2 (.branch 1 (.data 13006020234399258) (.data 12503646805691020)) (.data 12442107975729152))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 114489106107776) (.data 3971436016634518)) (.data 57589068989468)) (.branch 2 (.branch 1 (.data 61607049088525) (.data 967995031579)) (.data 350610259998))) (.branch 3 (.branch 2 (.branch 1 (.data 15763045418975241) (.data 12984098488534300)) (.data 9672060217331328)) (.branch 2 (.branch 1 (.data 14720708363943949) (.data 12961696708919436)) (.data 119503182839821)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 8563004341750534) (.data 3435767718396672)) (.data 7275283335)) (.branch 2 (.branch 1 (.data 5630291444482062) (.data 79408893445504)) (.data 8471084309528606))) (.branch 3 (.branch 2 (.branch 1 (.data 2953039254) (.data 36112085405207)) (.data 15248473955765002)) (.branch 2 (.branch 1 (.data 131982768423552) (.data 7442497330594176)) (.data 9702607342244992)))))))))) (.branch 385 (.branch 193 (.branch 97 (.branch 49 (.branch 25 (.branch 13 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 9064380864299032) (.data 5735674915539993)) (.branch 1 (.data 5630289854549782) (.data 14686007161228559))) (.branch 2 (.branch 1 (.data 10265904153938048) (.data 3484214957817878)) (.data 348735884051))) (.branch 3 (.branch 2 (.branch 1 (.data 5629813091991701) (.data 7318800097608475)) (.data 3940855851680656)) (.branch 2 (.branch 1 (.data 2872338326814738) (.data 9597157841915520)) (.data 10744432997793798)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 56723101) (.data 15296408718409738)) (.data 7340347965308928)) (.branch 2 (.branch 1 (.data 84490596794375) (.data 119571889800604)) (.data 14637145486527256))) (.branch 3 (.branch 2 (.branch 1 (.data 97583559347344) (.data 17456539434483728)) (.data 4295245843)) (.branch 2 (.branch 1 (.data 12446853134468246) (.data 2309421141245957)) (.data 4466793480214))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7389475168797195) (.data 15820220782363787)) (.data 39823259993608)) (.branch 2 (.branch 1 (.data 563156174766080) (.data 14637286725879450)) (.data 15230881796980766))) (.branch 3 (.branch 2 (.branch 1 (.data 6249974704767003) (.data 12385833135210499)) (.data 17452520706278289)) (.branch 2 (.branch 1 (.data 2868425584018700) (.data 12460257729445909)) (.data 7375530733079296)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7415175183761820) (.data 57526569961984)) (.data 15763290481328129)) (.branch 2 (.branch 1 (.data 57353382675328) (.data 4601356876776972)) (.data 52776587689998))) (.branch 3 (.branch 2 (.branch 1 (.data 119643622657408) (.data 114349244940288)) (.data 13373750117760)) (.branch 2 (.branch 1 (.data 12416755016140431) (.data 13005025143950992)) (.data 49134484766726)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 97141959852032) (.data 12385898927064472)) (.data 92361661090570)) (.branch 2 (.branch 1 (.data 7318349428313479) (.data 15199649071942154)) (.data 15873169732668187))) (.branch 3 (.branch 2 (.branch 1 (.data 13511734136784407) (.data 35427604186770)) (.data 626829115404)) (.branch 2 (.branch 1 (.data 686954303719552) (.data 131948400183446)) (.data 2850655693702038)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 16374342730403209) (.data 3940649693267328)) (.data 5066555004026889)) (.branch 2 (.branch 1 (.data 4583108062006559) (.data 21138079)) (.data 92812901138441))) (.branch 3 (.branch 2 (.branch 1 (.data 6311646918444442) (.data 7419920290072576)) (.data 624529638817793)) (.branch 2 (.branch 1 (.data 9641137232956059) (.data 10793562088443415)) (.data 6764195565749505))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 16347987706301824) (.data 1689644217401352)) (.data 7432702141661184)) (.branch 2 (.branch 1 (.data 75043881125248) (.data 3421680213117717)) (.data 6755401377054720))) (.branch 3 (.branch 2 (.branch 1 (.data 12443104930352128) (.data 26939412713356)) (.data 88787449644433)) (.branch 2 (.branch 1 (.data 14689616334749709) (.data 2872412127625344)) (.data 2736786700)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 6755538255906454) (.data 5191004848155)) (.data 14694562494676992)) (.branch 2 (.branch 1 (.data 2858733780605462) (.data 458760)) (.data 84112921020039))) (.branch 3 (.branch 2 (.branch 1 (.data 12446479694302086) (.data 7318356392689665)) (.data 101162586360453)) (.branch 2 (.branch 1 (.data 279469032576) (.data 62130728632970)) (.data 10722891349970581))))))) (.branch 48 (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 44256953778582) (.data 5630392904270738)) (.data 2815541161332374)) (.branch 2 (.branch 1 (.data 14073755546763264) (.data 17451448824856603)) (.data 57175412081413))) (.branch 3 (.branch 2 (.branch 1 (.data 124073055568795) (.data 30924045552899)) (.data 5743849047591684)) (.branch 2 (.branch 1 (.data 7882126995604736) (.data 48386038303501)) (.data 114352162078878)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 932286824451) (.data 7268729110)) (.data 119200689422336)) (.branch 2 (.branch 1 (.data 4578369650134400) (.data 8501430944464901)) (.data 17451689120728704))) (.branch 3 (.branch 2 (.branch 1 (.data 10815556643817344) (.data 556485836956)) (.data 12451627244404887)) (.branch 2 (.branch 1 (.data 15296547795402765) (.data 4622346883268617)) (.data 6870745128897290))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 10819644610840722) (.data 1222656932548361)) (.data 620743033457564)) (.branch 2 (.branch 1 (.data 381505961990) (.data 101155069757062)) (.data 127955669893143))) (.branch 3 (.branch 2 (.branch 1 (.data 14694079581636736) (.data 11258999110369306)) (.data 5634831226962073)) (.branch 2 (.branch 1 (.data 931498739328) (.data 7375737942377349)) (.data 10696056382047488)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 11259002558332955) (.data 450217052416)) (.data 5687298255487622)) (.branch 2 (.branch 1 (.data 11294497839252999) (.data 4556376185980570)) (.data 5123732265943041))) (.branch 3 (.branch 2 (.branch 1 (.data 9130860003655689) (.data 5055445124736)) (.data 7423903075257856)) (.branch 2 (.branch 1 (.data 4403427984768) (.data 15762839751002752)) (.data 12385658222200730)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12477257987899520) (.data 96762977488640)) (.data 4053895699)) (.branch 2 (.branch 1 (.data 996453386260) (.data 15309840423763968)) (.data 10190279139249933))) (.branch 3 (.branch 2 (.branch 1 (.data 7318796077368846) (.data 7358276484202523)) (.data 10696399987527437)) (.branch 2 (.branch 1 (.data 10133789873490688) (.data 7415484385610624)) (.data 7319277149585951)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 1746471154257564) (.data 12508972047468032)) (.data 659068192397)) (.branch 2 (.branch 1 (.data 15226039705880576) (.data 12429807155855360)) (.data 5123964718284812))) (.branch 3 (.branch 2 (.branch 1 (.data 4543807177375) (.data 3435355422328455)) (.data 5629499534213120)) (.branch 2 (.branch 1 (.data 3474459428126733) (.data 14170509348670363)) (.data 7345184618581261))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 2256650497016320) (.data 52778447880214)) (.data 27179090036374)) (.branch 2 (.branch 1 (.data 11879707800913537) (.data 9571044440604672)) (.data 6320413474817691))) (.branch 3 (.branch 2 (.branch 1 (.data 962110423064) (.data 9586367414672)) (.data 6813020739455763)) (.branch 2 (.branch 1 (.data 6393088) (.data 1134771749293466)) (.data 12500210313874570)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 485880856599) (.data 12385662137290011)) (.data 16888505850839062)) (.branch 2 (.branch 1 (.data 1746787358657303) (.data 124211532154390)) (.data 1126724576215563))) (.branch 3 (.branch 2 (.branch 1 (.data 5067311948333824) (.data 562950794379264)) (.data 60818688)) (.branch 2 (.branch 1 (.data 6192552606695427) (.data 7322754439628672)) (.data 10212264544044673)))))))) (.branch 96 (.branch 48 (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 17526662562777745) (.data 351679807505)) (.data 6755401653571456)) (.branch 2 (.branch 1 (.data 128301736103197) (.data 57690057345792)) (.data 7353774822066944))) (.branch 3 (.branch 2 (.branch 1 (.data 12948776641839135) (.data 4015416464640907)) (.data 14637490942004621)) (.branch 2 (.branch 1 (.data 17539890522619904) (.data 12385795281272832)) (.data 755916688011)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 52782732641432) (.data 5106992781)) (.data 17509413434687489)) (.branch 2 (.branch 1 (.data 119509637940736) (.data 3940655636318080)) (.data 12420085790738176))) (.branch 3 (.branch 2 (.branch 1 (.data 7881539900082070) (.data 7432698675511296)) (.data 35427079995416)) (.branch 2 (.branch 1 (.data 4640391687128348) (.data 451254765197)) (.data 6192793112559770))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 115107818374928) (.data 115108927981722)) (.data 5203748328574621)) (.branch 2 (.branch 1 (.data 114423054273543) (.data 12495571692552192)) (.data 7411575688267405))) (.branch 3 (.branch 2 (.branch 1 (.data 40063503633792) (.data 16374099773228048)) (.data 15209238599042055)) (.branch 2 (.branch 1 (.data 12478017398128774) (.data 12503892655325469)) (.data 15318980931616768)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 118747524238592) (.data 9008270627242911)) (.data 14636698820625284)) (.branch 2 (.branch 1 (.data 6316350704402445) (.data 15331595785356928)) (.data 15261358832945938))) (.branch 3 (.branch 2 (.branch 1 (.data 9640792830445717) (.data 16330736984589334)) (.data 15860290728118016)) (.branch 2 (.branch 1 (.data 58138824805916) (.data 3378016214713233)) (.data 10133339726200832)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 5673727778013214) (.data 620884555467136)) (.data 4064550890930176)) (.branch 2 (.branch 1 (.data 14685077342736150) (.data 12456167032751616)) (.data 97203700219913))) (.branch 3 (.branch 2 (.branch 1 (.data 1689784571399437) (.data 2854511232320521)) (.data 16889292410326272)) (.branch 2 (.branch 1 (.data 18006409285504) (.data 57246813896704)) (.data 7406860143641239)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 49447958905107) (.data 11352257847412352)) (.data 7323297224313728)) (.branch 2 (.branch 1 (.data 3984767634638987) (.data 11909944370528278)) (.data 5067477293844869))) (.branch 3 (.branch 2 (.branch 1 (.data 12482657048855446) (.data 30400198891192342)) (.data 9684501963836160)) (.branch 2 (.branch 1 (.data 7318353423368192) (.data 2370550022491008)) (.data 16378501055826048))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12481661935552774) (.data 65971010472832)) (.data 6293709274483463)) (.branch 2 (.branch 1 (.data 9570149216668544) (.data 17574937476726912)) (.data 9671922766138763))) (.branch 3 (.branch 2 (.branch 1 (.data 12499290345916055) (.data 15882108084274959)) (.data 9689551752841088)) (.branch 2 (.branch 1 (.data 88651615060753) (.data 668951392979990)) (.data 18348123358744)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 11259001216221184) (.data 552171736220)) (.data 14198094595712)) (.branch 2 (.branch 1 (.data 11821955195977729) (.data 3479335879247378)) (.data 2902713948178448))) (.branch 3 (.branch 2 (.branch 1 (.data 5066555006124942) (.data 14637151954141205)) (.data 3941062022270236)) (.branch 2 (.branch 1 (.data 4068201344270336) (.data 71300007886850)) (.data 5137299771755528))))))) (.branch 48 (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 26663195082903) (.data 15296482032749707)) (.data 14686144350601229)) (.branch 2 (.branch 1 (.data 688314646552) (.data 7411470461944710)) (.data 11259004974366745))) (.branch 3 (.branch 2 (.branch 1 (.data 9064615783057926) (.data 3989788671854080)) (.data 3453262705673472)) (.branch 2 (.branch 1 (.data 17592232184332) (.data 12442079756125841)) (.data 7881299347901197)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 9117322252371225) (.data 12385353459601024)) (.data 590021640192)) (.branch 2 (.branch 1 (.data 2345125179248137) (.data 75530260975117)) (.data 16906096459382807))) (.branch 3 (.branch 2 (.branch 1 (.data 65972308279303) (.data 5066961914873496)) (.data 128511327436800)) (.branch 2 (.branch 1 (.data 9627392532299776) (.data 16325555956059530)) (.data 71055943403146))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 6227636544228362) (.data 15248439570859292)) (.data 58108239937549)) (.branch 2 (.branch 1 (.data 9131100481863680) (.data 7797327744)) (.data 4055789184794655))) (.branch 3 (.branch 2 (.branch 1 (.data 11324969822716416) (.data 15762598712656918)) (.data 2814751962955798)) (.branch 2 (.branch 1 (.data 10133963800727053) (.data 123145570963328)) (.data 8501429812002828)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12385489055121682) (.data 3434950028232080)) (.data 43982363394048)) (.branch 2 (.branch 1 (.data 450183250061) (.data 16945680480403724)) (.data 49072960652943))) (.branch 3 (.branch 2 (.branch 1 (.data 14074198196977664) (.data 48899813642112)) (.data 53330657150471)) (.branch 2 (.branch 1 (.data 3489860123) (.data 83603453296660)) (.data 3377768482162304)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 128336328131725) (.data 43987738345484)) (.data 5158908593537024)) (.branch 2 (.branch 1 (.data 11822876734783515) (.data 3430512848801038)) (.data 12385586184749335))) (.branch 3 (.branch 2 (.branch 1 (.data 12460457382331919) (.data 39616806012032)) (.data 14074336441108110)) (.branch 2 (.branch 1 (.data 6311717269343744) (.data 48384482575756)) (.data 12486059208425472)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 518080872588) (.data 7375764536623104)) (.data 11848791282303122)) (.branch 2 (.branch 1 (.data 12442107940128401) (.data 9600935586333837)) (.data 3404088000086046))) (.branch 3 (.branch 2 (.branch 1 (.data 4600432125362181) (.data 577006639269273)) (.data 14175145562652672)) (.branch 2 (.branch 1 (.data 563299215591552) (.data 415806963712)) (.data 179071827999))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 124074922134276) (.data 15200270764443674)) (.data 10696056094330524)) (.branch 2 (.branch 1 (.data 97686911352851) (.data 7375972823205784)) (.data 5630224846816896))) (.branch 3 (.branch 2 (.branch 1 (.data 206192184072) (.data 7908171375165441)) (.data 10133175672209408)) (.branch 2 (.branch 1 (.data 15899457023410847) (.data 4563403675)) (.data 15230503787644813)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 14729710600733707) (.data 12389297057432460)) (.data 57621281587220)) (.branch 2 (.branch 1 (.data 12947857283973276) (.data 15820223525814298)) (.data 15270574502710656))) (.branch 3 (.branch 2 (.branch 1 (.data 585189739904) (.data 12481656023681925)) (.data 620132902633472)) (.branch 2 (.branch 1 (.data 492437) (.data 3941647716974593)) (.data 15318848911803280))))))))) (.branch 192 (.branch 96 (.branch 48 (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 3941336900550669) (.data 562987803099165)) (.data 7406798923795730)) (.branch 2 (.branch 1 (.data 71201162775445) (.data 1693249523680896)) (.data 14738679056777216))) (.branch 3 (.branch 2 (.branch 1 (.data 110754080688775) (.data 17583427801173388)) (.data 11276591258912534)) (.branch 2 (.branch 1 (.data 1755751788004224) (.data 110610723569677)) (.data 101533056486784)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 14768814713880603) (.data 5700796293448473)) (.data 7437649663148045)) (.branch 2 (.branch 1 (.data 43981872301441) (.data 7384629625687424)) (.data 278663712282))) (.branch 3 (.branch 2 (.branch 1 (.data 53469390226560) (.data 2308979028264576)) (.data 549756010524)) (.branch 2 (.branch 1 (.data 15199855452800653) (.data 57690064093448)) (.data 450199814272))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 97031926317056) (.data 132869163221278)) (.data 13045366975071872)) (.branch 2 (.branch 1 (.data 2920305901175168) (.data 9007955192172055)) (.data 7319139712716189))) (.branch 3 (.branch 2 (.branch 1 (.data 26972409299840) (.data 16919292501245973)) (.data 620385798934)) (.branch 2 (.branch 1 (.data 57182120837128) (.data 962077294595)) (.data 114562615872275)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 5067546074482304) (.data 88924882321420)) (.data 10159526928138496)) (.branch 2 (.branch 1 (.data 15323246656326400) (.data 6320336434234261)) (.data 12434208469486336))) (.branch 3 (.branch 2 (.branch 1 (.data 12384902465142784) (.data 12389331381534848)) (.data 10163889545152142)) (.branch 2 (.branch 1 (.data 57174611148823) (.data 282159727616)) (.data 97444272719497)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 58144193511455) (.data 6756333653573895)) (.data 12428882449796749)) (.branch 2 (.branch 1 (.data 31235741335552) (.data 3470814639047808)) (.data 57586938744192))) (.branch 3 (.branch 2 (.branch 1 (.data 7353708249844864) (.data 12385318013927424)) (.data 61572707794944)) (.branch 2 (.branch 1 (.data 15820673922383877) (.data 15252879224867481)) (.data 15199862178414600)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 14742705292708480) (.data 606930477714189)) (.data 17570883006990734)) (.branch 2 (.branch 1 (.data 16888602801736470) (.data 9622927914090523)) (.data 16914890123902998))) (.branch 3 (.branch 2 (.branch 1 (.data 13066976352487962) (.data 8506268677524224)) (.data 12500313393286016)) (.branch 2 (.branch 1 (.data 7318589967583509) (.data 1178683471773706)) (.data 11263744239730714))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12962113884520458) (.data 5744779168057346)) (.data 6755399504396694)) (.branch 2 (.branch 1 (.data 11260029915153177) (.data 26388302318336)) (.data 3958554860273664))) (.branch 3 (.branch 2 (.branch 1 (.data 15278819485369349) (.data 15851355317338385)) (.data 16374274248248083)) (.branch 2 (.branch 1 (.data 9571118589857027) (.data 15200269902203153)) (.data 8488573364109312)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7964969639742208) (.data 7415553096631703)) (.data 13063160246635274)) (.branch 2 (.branch 1 (.data 638170668468992) (.data 453656135322)) (.data 1812957281389952))) (.branch 3 (.branch 2 (.branch 1 (.data 52879652028430) (.data 452060203788)) (.data 15199791281602573)) (.branch 2 (.branch 1 (.data 5110533294638876) (.data 15802289294082048)) (.data 4068883976080512))))))) (.branch 48 (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 61577267349504) (.data 12503661544473244)) (.data 4600364487885721)) (.branch 2 (.branch 1 (.data 1811998411492608) (.data 22753948812928)) (.data 962073052170))) (.branch 3 (.branch 2 (.branch 1 (.data 7371641369939207) (.data 4503668369917211)) (.data 4626752445877633)) (.branch 2 (.branch 1 (.data 7433145330878102) (.data 110123012081304)) (.data 88614570737666)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 2340279420011392) (.data 12482308890169220)) (.data 5629811993085580)) (.branch 2 (.branch 1 (.data 5106166386852766) (.data 57174632284173)) (.data 7375527004340480))) (.branch 3 (.branch 2 (.branch 1 (.data 5695512158145805) (.data 131941959962129)) (.data 14690334340926720)) (.branch 2 (.branch 1 (.data 44873879470096) (.data 57488420684440)) (.data 6756126907793418))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 140928614416) (.data 57930567450646)) (.data 4631178980409357)) (.branch 2 (.branch 1 (.data 52948358922271) (.data 4600360188708105)) (.data 576662758719515))) (.branch 3 (.branch 2 (.branch 1 (.data 12477264958586893) (.data 16325549475497618)) (.data 13066664931229703)) (.branch 2 (.branch 1 (.data 31204594155533) (.data 832152011782)) (.data 415035002270)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 15877981650192896) (.data 14637148955510784)) (.data 15200030231101440)) (.branch 2 (.branch 1 (.data 481634025500) (.data 5629850417105814)) (.data 12947851909106582))) (.branch 3 (.branch 2 (.branch 1 (.data 2684356225) (.data 8444600954011679)) (.data 13511596181979904)) (.branch 2 (.branch 1 (.data 5186228094174998) (.data 16374171437106445)) (.data 584115867136)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 14689853365111424) (.data 118754277064706)) (.data 7881683273616000)) (.branch 2 (.branch 1 (.data 21994527525658) (.data 8571792677768209)) (.data 84014123991051))) (.branch 3 (.branch 2 (.branch 1 (.data 7401912290770957) (.data 9628154662669952)) (.data 57558735849109)) (.branch 2 (.branch 1 (.data 451823484948) (.data 5150249903917952)) (.data 16444880020570131)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 4024215030648219) (.data 14637592142151696)) (.data 2304580666851355)) (.branch 2 (.branch 1 (.data 3496485115135878) (.data 5954275584)) (.data 8572548564716928))) (.branch 3 (.branch 2 (.branch 1 (.data 15763635662277126) (.data 12996438982623232)) (.data 8445178939541140)) (.branch 2 (.branch 1 (.data 119539409094919) (.data 114385448126592)) (.data 7951668119502848))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 15762909286105095) (.data 12389949857317270)) (.data 15248473957910680)) (.branch 2 (.branch 1 (.data 3378149618352768) (.data 2738997122)) (.data 12947856992584832))) (.branch 3 (.branch 2 (.branch 1 (.data 7938473952986263) (.data 4033355737973765)) (.data 3377704615661449)) (.branch 2 (.branch 1 (.data 14742251905631888) (.data 242460131328)) (.data 12385929813557260)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7882059299522186) (.data 14100900327359496)) (.data 119196648210452)) (.branch 2 (.branch 1 (.data 9609735416315904) (.data 15200473384502150)) (.data 15314244438687744))) (.branch 3 (.branch 2 (.branch 1 (.data 932276375040) (.data 34407976080)) (.data 97033545433244)) (.branch 2 (.branch 1 (.data 11830989928481939) (.data 57798211669376)) (.data 97650439556617)))))))) (.branch 96 (.branch 48 (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7336189614981270) (.data 240524853253)) (.data 7318555599408007)) (.branch 2 (.branch 1 (.data 57182974738445) (.data 16919731651282707)) (.data 11822402724036636))) (.branch 3 (.branch 2 (.branch 1 (.data 13066601599647760) (.data 11390946397113755)) (.data 105833937931656)) (.branch 2 (.branch 1 (.data 5686984987115776) (.data 412317305226)) (.data 2733002138)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 62162941083665) (.data 7451051856758424)) (.data 101643387408000)) (.branch 2 (.branch 1 (.data 7446345386295296) (.data 17451861468872717)) (.data 625072388030494))) (.branch 3 (.branch 2 (.branch 1 (.data 7318353480155164) (.data 10815692435865609)) (.data 2415921928)) (.branch 2 (.branch 1 (.data 7416140460457991) (.data 15819773348889229)) (.data 9570359953278989))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12947853234356240) (.data 15248785316040576)) (.data 15200439834250011)) (.branch 2 (.branch 1 (.data 27453450045085) (.data 7319345839835909)) (.data 7415106428306451))) (.branch 3 (.branch 2 (.branch 1 (.data 53326353874944) (.data 12490492403336859)) (.data 14689475395733120)) (.branch 2 (.branch 1 (.data 7428506772703232) (.data 93217991164697)) (.data 15881486611775500)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 102153123676831) (.data 7415111828586522)) (.data 5966399104)) (.branch 2 (.branch 1 (.data 13550728387969041) (.data 16941446984646795)) (.data 9552066183175))) (.branch 3 (.branch 2 (.branch 1 (.data 4600359399981056) (.data 3382098339774488)) (.data 206194081799)) (.branch 2 (.branch 1 (.data 12947854886701577) (.data 5661179213465610)) (.data 2349044353469846)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 30786350910866) (.data 9570458445807621)) (.data 114390609382168)) (.branch 2 (.branch 1 (.data 7433391761081992) (.data 5687022883047688)) (.data 58002755502108))) (.branch 3 (.branch 2 (.branch 1 (.data 97547565662224) (.data 7318356642450829)) (.data 17496222516379659)) (.branch 2 (.branch 1 (.data 1720082921160713) (.data 6469716736)) (.data 17587794709020676)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 57174632072986) (.data 14690269138206733)) (.data 6250525534618881)) (.branch 2 (.branch 1 (.data 2252250309558275) (.data 12402731725619213)) (.data 38194971))) (.branch 3 (.branch 2 (.branch 1 (.data 15314863152956301) (.data 12384967753467392)) (.data 13066976826130439)) (.branch 2 (.branch 1 (.data 48383119442304) (.data 14636809944304256)) (.data 39584062784512))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12442526703570432) (.data 15310493294002176)) (.data 7371436551325718)) (.branch 2 (.branch 1 (.data 15864515612722824) (.data 57174659614592)) (.data 15873340159823744))) (.branch 3 (.branch 2 (.branch 1 (.data 44324121661056) (.data 101365563297159)) (.data 97690910526870)) (.branch 2 (.branch 1 (.data 14637076796882962) (.data 10190960963553431)) (.data 5067003018706944)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 119608397250573) (.data 12495300331588352)) (.data 11937088537005460)) (.branch 2 (.branch 1 (.data 13019114555572241) (.data 7319105363249942)) (.data 17588818817517975))) (.branch 3 (.branch 2 (.branch 1 (.data 206209220614) (.data 119125212922880)) (.data 26702080591488)) (.branch 2 (.branch 1 (.data 79165105782791) (.data 6831197070036491)) (.data 584143142923))))))) (.branch 48 (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 6861296211329024) (.data 8444631870275981)) (.data 9605339485965325)) (.branch 2 (.branch 1 (.data 7415663692236416) (.data 317022274965)) (.data 415821594646))) (.branch 3 (.branch 2 (.branch 1 (.data 1733277002403098) (.data 5630499456649238)) (.data 12947850594255772)) (.branch 2 (.branch 1 (.data 377957303816) (.data 15230888992326912)) (.data 7319105308934400)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 10740930181071767) (.data 30792254589190)) (.data 15200301602785792)) (.branch 2 (.branch 1 (.data 7318767080196104) (.data 3478924080185344)) (.data 97547297243160))) (.branch 3 (.branch 2 (.branch 1 (.data 12384906252402688) (.data 962125105693)) (.data 7437096954643229)) (.branch 2 (.branch 1 (.data 5699873938620700) (.data 12442144186827274)) (.data 17025629394632704))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 563053080870912) (.data 7318357447738887)) (.data 15859359248846221)) (.branch 2 (.branch 1 (.data 106103946186127) (.data 14074683796226957)) (.data 12385626492452864))) (.branch 3 (.branch 2 (.branch 1 (.data 2252081717051392) (.data 15819983753854999)) (.data 17539412976156703)) (.branch 2 (.branch 1 (.data 6865799965147140) (.data 4832151700)) (.data 9800079376404)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 309273395219) (.data 12504092934950029)) (.data 13511695496382208)) (.branch 2 (.branch 1 (.data 6852500089405444) (.data 5726601006284955)) (.data 49381657018368))) (.branch 3 (.branch 2 (.branch 1 (.data 7437443787720448) (.data 15199657078999694)) (.data 7978056371142675)) (.branch 2 (.branch 1 (.data 15208893124922763) (.data 119609470487424)) (.data 16445326730723328)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 15319426792852096) (.data 15199648798998528)) (.data 124181195014157)) (.branch 2 (.branch 1 (.data 3489697421) (.data 1223002943704320)) (.data 48627351470082))) (.branch 3 (.branch 2 (.branch 1 (.data 6878653764176273) (.data 17575040562596736)) (.data 7318589937811456)) (.branch 2 (.branch 1 (.data 11377780717948676) (.data 119193934496150)) (.data 104463335437)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 13084224666485511) (.data 7349137620142208)) (.data 15221849696763904)) (.branch 2 (.branch 1 (.data 3490090880) (.data 687240904714)) (.data 71128171151381))) (.branch 3 (.branch 2 (.branch 1 (.data 3940649942712329) (.data 12389302405169174)) (.data 7345046967862528)) (.branch 2 (.branch 1 (.data 14759885479002125) (.data 57967039057408)) (.data 9570596448976920))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 9007447020668928) (.data 14755761456629402)) (.data 695889423450112)) (.branch 2 (.branch 1 (.data 4011877445848704) (.data 12384905149533056)) (.data 3976143283685376))) (.branch 3 (.branch 2 (.branch 1 (.data 7318592062555420) (.data 102055727546395)) (.data 36080168468608)) (.branch 2 (.branch 1 (.data 2815199933367942) (.data 6755405411650816)) (.data 79169132561920)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12947849522184220) (.data 46366746)) (.data 932008363776)) (.branch 2 (.branch 1 (.data 110714658442241) (.data 131948670504704)) (.data 10762054229394716))) (.branch 3 (.branch 2 (.branch 1 (.data 16396673308065793) (.data 6839409270081155)) (.data 115105128056448)) (.branch 2 (.branch 1 (.data 7376486122407572) (.data 5686949031610752)) (.data 1)))))))))))
def hint6 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab6 (0 + ((h*1598555368+2314565849)%4294967291)%4102)) ^^^ (grab tab6 (4102 + ((h*612482196+27919628)%4294967291)%4102)) ^^^ (grab tab6 (8204 + ((h*475819196+3161566098)%4294967291)%4102))) 0
def bank6 : Cache := (.node [56, 146, 292, 466, 65103, 65319, 65481] 0 (.node [56, 64, 146, 292, 316, 65031, 65175, 65481] 0 (.node [12, 146, 292, 448, 65031, 65145] 0 (.node [4, 56, 146, 448, 65097, 65327] 0 (.node [4, 56, 64, 146, 65319, 65481] 0 (.node [4, 16, 64, 186, 292, 448, 65031, 65097] 0 (.node [4, 16, 56, 64, 146, 292, 65031, 65481] 0 (.node [4, 8, 146, 448, 65145, 65319] 0 (.node [2, 56, 64, 292, 65175, 65481] 0 .leaf .leaf) .leaf) (.node [4, 16, 56, 146, 448, 65097, 65319, 65481] 0 (.node [4, 16, 56, 64, 146, 448, 65097, 65319] 0 .leaf .leaf) .leaf)) (.node [4, 56, 64, 146, 186, 292, 65031, 65481] 0 (.node [4, 16, 186, 448, 65097, 65319] 0 (.node [4, 16, 186, 292, 448, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 64, 146, 186, 448, 65097, 65319] 0 .leaf .leaf))) (.node [4, 56, 146, 300, 448, 65097, 65327] 0 (.node [4, 56, 146, 186, 448, 65097, 65319, 65481] 0 (.node [4, 56, 128, 466, 65097, 65319] 0 (.node [4, 56, 80, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 466, 65031, 65145, 65481] 0 .leaf .leaf)) (.node [4, 56, 146, 448, 65039, 65097, 65327] 0 (.node [4, 56, 146, 448, 466, 65097, 65145, 65319] 0 (.node [4, 56, 146, 420, 448, 65097, 65447] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65159, 65447] 0 .leaf .leaf)))) (.node [4, 146, 292, 448, 65039, 65145] 0 (.node [4, 56, 186, 448, 466, 65097, 65319] 0 (.node [4, 56, 146, 466, 65097, 65319, 65481] 0 (.node [4, 56, 146, 448, 65145, 65319, 65481] 0 (.node [4, 56, 146, 448, 65097, 65447] 0 .leaf .leaf) .leaf) (.node [4, 56, 186, 292, 466, 65031, 65097, 65481] 0 .leaf .leaf)) (.node [4, 146, 186, 292, 448, 65031, 65145, 65481] 0 (.node [4, 56, 420, 466, 65031, 65097] 0 (.node [4, 56, 292, 466, 65097, 65159] 0 .leaf .leaf) .leaf) (.node [4, 146, 186, 448, 65097, 65145, 65319] 0 .leaf .leaf))) (.node [12, 56, 146, 448, 65097, 65103, 65319] 0 (.node [12, 56, 146, 316, 448, 65097, 65103, 65319] 0 (.node [4, 186, 292, 448, 466, 65031, 65097, 65145] 0 (.node [4, 146, 300, 448, 65031, 65145] 0 .leaf .leaf) .leaf) (.node [12, 56, 146, 316, 448, 65097, 65319] 0 .leaf .leaf)) (.node [12, 146, 292, 316, 448, 65031, 65145] 0 (.node [12, 146, 292, 316, 448, 65031, 65103, 65145] 0 (.node [12, 56, 146, 448, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [12, 146, 292, 448, 65031, 65103, 65145] 0 .leaf .leaf))))) (.node [16, 186, 448, 484, 65031, 65097, 65319] 0 (.node [16, 64, 186, 292, 65031, 65481] 0 (.node [16, 56, 146, 448, 484, 65097, 65103, 65319] 0 (.node [16, 56, 146, 292, 448, 65103, 65319, 65481] 0 (.node [16, 56, 68, 146, 292, 448, 65031, 65097] 0 (.node [16, 56, 64, 146, 292, 65031, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 484, 65031, 65103, 65481] 0 .leaf .leaf)) (.node [16, 56, 402, 484, 65031, 65097] 0 (.node [16, 56, 292, 448, 65103, 65171] 0 (.node [16, 56, 146, 484, 65031, 65097, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [16, 64, 186, 292, 448, 65031, 65097, 65319] 0 .leaf .leaf))) (.node [16, 186, 292, 448, 65025, 65103] 0 (.node [16, 186, 256, 484, 65031, 65097] 0 (.node [16, 146, 312, 484, 65031, 65097] 0 (.node [16, 146, 292, 448, 65081, 65103] 0 .leaf .leaf) .leaf) (.node [16, 186, 292, 448, 484, 65031, 65097, 65103] 0 .leaf .leaf)) (.node [16, 186, 292, 448, 65097, 65103, 65319] 0 (.node [16, 186, 292, 448, 65031, 65103, 65481] 0 (.node [16, 186, 292, 448, 65031, 65097, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [16, 186, 292, 484, 65031, 65097, 65481] 0 .leaf .leaf)))) (.node [20, 56, 146, 316, 448, 65097, 65175, 65319] 0 (.node [16, 292, 448, 65031, 65097, 65171, 65211] 0 (.node [16, 292, 442, 448, 65031, 65097] 0 (.node [16, 292, 402, 442, 448, 65031, 65097] 0 (.node [16, 292, 312, 442, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [16, 292, 448, 65031, 65081, 65097, 65211] 0 .leaf .leaf)) (.node [20, 56, 146, 292, 448, 65031, 65097, 65471] 0 (.node [20, 56, 64, 146, 292, 448, 65031, 65097] 0 (.node [16, 292, 448, 65031, 65097, 65211] 0 .leaf .leaf) .leaf) (.node [20, 56, 146, 292, 448, 65031, 65097, 65481] 0 .leaf .leaf))) (.node [20, 186, 292, 316, 448, 65031, 65097, 65175] 0 (.node [20, 56, 146, 448, 65097, 65319] 0 (.node [20, 56, 146, 448, 65097, 65175, 65319] 0 (.node [20, 56, 146, 316, 448, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [20, 186, 292, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [32, 64, 146, 316, 65031, 65481] 0 (.node [20, 186, 292, 448, 65031, 65097, 65175] 0 (.node [20, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 64, 146, 186, 292, 65031, 65319, 65481] 0 .leaf .leaf)))))) (.node [56, 96, 146, 292, 65031, 65145, 65481] 0 (.node [56, 66, 292, 448, 65097, 65103, 65175] 0 (.node [56, 64, 186, 292, 448, 65097, 65175, 65319] 0 (.node [56, 64, 146, 292, 65031, 65483] 0 (.node [56, 64, 146, 292, 65031, 65099, 65483] 0 (.node [56, 64, 146, 292, 480, 65031, 65513] 0 (.node [56, 64, 146, 292, 450, 65031, 65483] 0 .leaf .leaf) .leaf) (.node [56, 64, 146, 292, 65031, 65129, 65513] 0 .leaf .leaf)) (.node [56, 64, 146, 316, 448, 65097, 65175, 65319] 0 (.node [56, 64, 146, 292, 65175, 65319, 65481] 0 (.node [56, 64, 146, 292, 65031, 65513] 0 .leaf .leaf) .leaf) (.node [56, 64, 146, 316, 65031, 65319, 65481] 0 .leaf .leaf))) (.node [56, 66, 146, 292, 466, 65031, 65481] 0 (.node [56, 64, 292, 450, 65097, 65175] 0 (.node [56, 64, 292, 448, 65099, 65175] 0 (.node [56, 64, 186, 292, 65031, 65175, 65481] 0 .leaf .leaf) .leaf) (.node [56, 66, 146, 292, 466, 65031, 65103, 65481] 0 .leaf .leaf)) (.node [56, 66, 292, 448, 466, 65097, 65103, 65175] 0 (.node [56, 66, 146, 292, 65031, 65481] 0 (.node [56, 66, 146, 292, 65031, 65103, 65481] 0 .leaf .leaf) .leaf) (.node [56, 66, 292, 448, 466, 65097, 65175] 0 .leaf .leaf)))) (.node [56, 68, 146, 448, 65097, 65103, 65319] 0 (.node [56, 68, 146, 292, 484, 65031, 65481] 0 (.node [56, 68, 146, 292, 448, 65031, 65097, 65519] 0 (.node [56, 68, 146, 186, 292, 448, 65031, 65097] 0 (.node [56, 66, 292, 448, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 68, 146, 292, 484, 65031, 65103, 65481] 0 .leaf .leaf)) (.node [56, 68, 146, 448, 484, 65097, 65103, 65319] 0 (.node [56, 68, 146, 292, 65031, 65481] 0 (.node [56, 68, 146, 292, 65031, 65103, 65481] 0 .leaf .leaf) .leaf) (.node [56, 68, 146, 448, 484, 65097, 65319] 0 .leaf .leaf))) (.node [56, 80, 146, 292, 466, 65031, 65481] 0 (.node [56, 80, 146, 292, 448, 65031, 65097, 65531] 0 (.node [56, 80, 146, 292, 448, 65031, 65097, 65319] 0 (.node [56, 68, 146, 448, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [56, 80, 146, 292, 466, 65031, 65145, 65481] 0 .leaf .leaf)) (.node [56, 96, 146, 292, 484, 65031, 65145, 65481] 0 (.node [56, 80, 146, 292, 65031, 65481] 0 (.node [56, 80, 146, 292, 65031, 65145, 65481] 0 .leaf .leaf) .leaf) (.node [56, 96, 146, 292, 484, 65031, 65481] 0 .leaf .leaf))))) (.node [56, 146, 292, 316, 484, 65031, 65145, 65481] 0 (.node [56, 146, 186, 292, 448, 65103, 65319, 65481] 0 (.node [56, 132, 146, 448, 65097, 65319] 0 (.node [56, 132, 146, 448, 484, 65097, 65319] 0 (.node [56, 132, 146, 448, 484, 65097, 65175, 65319] 0 (.node [56, 96, 146, 292, 65031, 65481] 0 .leaf .leaf) .leaf) (.node [56, 132, 146, 448, 65097, 65175, 65319] 0 .leaf .leaf)) (.node [56, 132, 292, 466, 65031, 65097] 0 (.node [56, 132, 292, 466, 484, 65031, 65097, 65175] 0 (.node [56, 132, 292, 466, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 132, 292, 466, 65031, 65097, 65175] 0 .leaf .leaf))) (.node [56, 146, 272, 316, 484, 65031, 65097] 0 (.node [56, 146, 186, 484, 65031, 65097, 65319, 65481] 0 (.node [56, 146, 186, 448, 484, 65097, 65103, 65319] 0 (.node [56, 146, 186, 292, 484, 65031, 65103, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 272, 316, 466, 484, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 316, 448, 65103, 65175, 65481] 0 (.node [56, 146, 272, 484, 65031, 65097] 0 (.node [56, 146, 272, 466, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 466, 65031, 65103, 65481] 0 .leaf .leaf)))) (.node [56, 146, 292, 448, 65145, 65175, 65319, 65481] 0 (.node [56, 146, 292, 448, 65041, 65103, 65145, 65175] 0 (.node [56, 146, 292, 448, 65041, 65103] 0 (.node [56, 146, 292, 448, 484, 65103, 65145, 65175] 0 (.node [56, 146, 292, 448, 466, 65103, 65145, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65041, 65103, 65145] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65103, 65171, 65211] 0 (.node [56, 146, 292, 448, 65081, 65103, 65211] 0 (.node [56, 146, 292, 448, 65041, 65103, 65175] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65103, 65211] 0 .leaf .leaf))) (.node [56, 146, 292, 466, 65031, 65101, 65481] 0 (.node [56, 146, 292, 466, 484, 65031, 65103, 65145] 0 (.node [56, 146, 292, 464, 65031, 65103, 65481] 0 (.node [56, 146, 292, 452, 65031, 65145, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 484, 65097, 65103, 65175] 0 .leaf .leaf)) (.node [56, 146, 292, 466, 65097, 65175, 65319, 65481] 0 (.node [56, 146, 292, 466, 65031, 65145, 65319, 65481] 0 (.node [56, 146, 292, 466, 65031, 65103, 65175, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 65103, 65175, 65481] 0 .leaf .leaf))))))) (.node [80, 186, 292, 448, 65031, 65097] 0 (.node [56, 186, 292, 484, 65031, 65097, 65175, 65481] 0 (.node [56, 146, 402, 442, 484, 65031, 65097] 0 (.node [56, 146, 316, 448, 65097, 65103, 65145, 65319] 0 (.node [56, 146, 316, 448, 466, 65097, 65103, 65319] 0 (.node [56, 146, 292, 484, 65103, 65175, 65481] 0 (.node [56, 146, 292, 484, 65031, 65145, 65175, 65481] 0 (.node [56, 146, 292, 484, 65031, 65113, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 312, 442, 484, 65031, 65097] 0 (.node [56, 146, 308, 448, 65097, 65103, 65319] 0 .leaf .leaf) .leaf)) (.node [56, 146, 316, 448, 65031, 65145, 65319, 65481] 0 (.node [56, 146, 316, 448, 484, 65097, 65103, 65175] 0 (.node [56, 146, 316, 448, 484, 65031, 65103, 65145] 0 .leaf .leaf) .leaf) (.node [56, 146, 316, 448, 65095, 65097, 65319] 0 .leaf .leaf))) (.node [56, 146, 316, 466, 65031, 65097, 65319, 65481] 0 (.node [56, 146, 316, 448, 65103, 65319, 65481] 0 (.node [56, 146, 316, 448, 65103, 65145, 65319] 0 (.node [56, 146, 316, 448, 65097, 65175, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 316, 466, 484, 65031, 65097, 65103] 0 .leaf .leaf)) (.node [56, 146, 316, 484, 65031, 65145, 65481] 0 (.node [56, 146, 316, 484, 65031, 65103, 65481] 0 (.node [56, 146, 316, 484, 65031, 65097, 65175, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 356, 448, 65097, 65175, 65319] 0 .leaf .leaf)))) (.node [56, 146, 484, 65097, 65175, 65319, 65481] 0 (.node [56, 146, 448, 484, 65103, 65145, 65319] 0 (.node [56, 146, 448, 484, 65047, 65097, 65319] 0 (.node [56, 146, 448, 466, 484, 65097, 65175, 65319] 0 (.node [56, 146, 442, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65097, 65145, 65175, 65319] 0 .leaf .leaf)) (.node [56, 146, 466, 484, 65097, 65175, 65319] 0 (.node [56, 146, 466, 484, 65097, 65103, 65319] 0 (.node [56, 146, 466, 484, 65031, 65097, 65145, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 484, 65031, 65145, 65319, 65481] 0 .leaf .leaf))) (.node [56, 186, 292, 448, 65097, 65175, 65319, 65481] 0 (.node [56, 186, 292, 448, 484, 65097, 65103, 65175] 0 (.node [56, 186, 292, 448, 466, 65097, 65103, 65319] 0 (.node [56, 146, 484, 65103, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [56, 186, 292, 448, 65031, 65103, 65175, 65481] 0 .leaf .leaf)) (.node [56, 186, 292, 466, 65031, 65097, 65319, 65481] 0 (.node [56, 186, 292, 466, 484, 65031, 65097, 65103] 0 (.node [56, 186, 292, 448, 65103, 65175, 65481] 0 .leaf .leaf) .leaf) (.node [56, 186, 292, 466, 65031, 65103, 65481] 0 .leaf .leaf))))) (.node [56, 292, 466, 65031, 65103, 65175, 65481] 0 (.node [56, 292, 448, 466, 65103, 65145, 65175] 0 (.node [56, 292, 316, 466, 65031, 65097, 65175, 65481] 0 (.node [56, 186, 466, 484, 65031, 65097, 65319] 0 (.node [56, 186, 448, 484, 65097, 65175, 65319] 0 (.node [56, 186, 448, 466, 484, 65031, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [56, 292, 316, 448, 466, 65097, 65103, 65175] 0 .leaf .leaf)) (.node [56, 292, 448, 466, 65031, 65103, 65145, 65175] 0 (.node [56, 292, 448, 450, 65097, 65175, 65483] 0 (.node [56, 292, 420, 466, 65031, 65097, 65447] 0 .leaf .leaf) .leaf) (.node [56, 292, 448, 466, 65097, 65145, 65175, 65319] 0 .leaf .leaf))) (.node [56, 292, 450, 65097, 65175, 65483] 0 (.node [56, 292, 448, 65099, 65175, 65483] 0 (.node [56, 292, 448, 65097, 65175, 65483] 0 (.node [56, 292, 448, 65097, 65099, 65175, 65483] 0 .leaf .leaf) .leaf) (.node [56, 292, 448, 65103, 65171, 65211] 0 .leaf .leaf)) (.node [56, 292, 466, 65031, 65097, 65159, 65447] 0 (.node [56, 292, 466, 484, 65097, 65103, 65175] 0 (.node [56, 292, 466, 484, 65031, 65097, 65145, 65175] 0 .leaf .leaf) .leaf) (.node [56, 292, 466, 65031, 65097, 65447] 0 .leaf .leaf)))) (.node [56, 448, 466, 484, 65097, 65175, 65319] 0 (.node [56, 316, 448, 466, 484, 65031, 65097, 65175] 0 (.node [56, 292, 466, 65097, 65175, 65319, 65481] 0 (.node [56, 292, 466, 65097, 65159, 65447] 0 (.node [56, 292, 466, 65031, 65145, 65175, 65481] 0 .leaf .leaf) .leaf) (.node [56, 292, 466, 65103, 65175, 65481] 0 .leaf .leaf)) (.node [56, 402, 442, 484, 65031, 65097] 0 (.node [56, 316, 466, 484, 65031, 65097, 65175] 0 (.node [56, 316, 448, 466, 65097, 65175, 65319] 0 .leaf .leaf) .leaf) (.node [56, 420, 466, 65031, 65097, 65447] 0 .leaf .leaf))) (.node [64, 146, 316, 448, 65031, 65129] 0 (.node [64, 146, 186, 292, 316, 65031, 65481] 0 (.node [60, 186, 292, 448, 466, 65031, 65097] 0 (.node [56, 466, 484, 65097, 65175, 65319] 0 .leaf .leaf) .leaf) (.node [64, 146, 186, 316, 448, 65031, 65097, 65319] 0 .leaf .leaf)) (.node [80, 186, 292, 448, 466, 65031, 65097] 0 (.node [64, 186, 292, 316, 448, 65031, 65097, 65175] 0 (.node [64, 146, 316, 480, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [80, 186, 292, 448, 466, 65031, 65097, 65145] 0 .leaf .leaf)))))) (.node [146, 316, 448, 65031, 65145, 65319, 65481] 0 (.node [146, 292, 316, 448, 466, 65031, 65103, 65145] 0 (.node [146, 186, 292, 448, 65031, 65145, 65319, 65481] 0 (.node [96, 146, 316, 448, 65031, 65097, 65145] 0 (.node [96, 146, 316, 448, 484, 65031, 65097, 65145] 0 (.node [96, 146, 316, 448, 484, 65031, 65097] 0 (.node [80, 186, 292, 448, 65031, 65097, 65145] 0 .leaf .leaf) .leaf) (.node [96, 146, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [146, 186, 292, 316, 484, 65031, 65097, 65481] 0 (.node [146, 186, 292, 316, 448, 65031, 65103, 65481] 0 (.node [120, 186, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [146, 186, 292, 448, 484, 65031, 65103, 65145] 0 .leaf .leaf))) (.node [146, 186, 316, 448, 65031, 65097, 65319, 65481] 0 (.node [146, 186, 292, 484, 65031, 65145, 65481] 0 (.node [146, 186, 292, 448, 65103, 65145, 65319] 0 (.node [146, 186, 292, 448, 65097, 65103, 65145, 65319] 0 .leaf .leaf) .leaf) (.node [146, 186, 316, 448, 484, 65031, 65097, 65103] 0 .leaf .leaf)) (.node [146, 186, 448, 484, 65031, 65097, 65145, 65319] 0 (.node [146, 186, 316, 484, 65031, 65097, 65481] 0 (.node [146, 186, 316, 448, 65097, 65103, 65319] 0 .leaf .leaf) .leaf) (.node [146, 292, 300, 448, 65031, 65145, 65327] 0 .leaf .leaf)))) (.node [146, 292, 448, 65081, 65103, 65211] 0 (.node [146, 292, 316, 466, 65031, 65145, 65481] 0 (.node [146, 292, 316, 448, 65103, 65145, 65175] 0 (.node [146, 292, 316, 448, 65097, 65103, 65145, 65175] 0 (.node [146, 292, 316, 448, 65031, 65145, 65175, 65481] 0 .leaf .leaf) .leaf) (.node [146, 292, 316, 466, 484, 65031, 65097, 65145] 0 .leaf .leaf)) (.node [146, 292, 448, 65031, 65145, 65327] 0 (.node [146, 292, 448, 65031, 65039, 65145, 65327] 0 (.node [146, 292, 316, 484, 65031, 65145, 65481] 0 .leaf .leaf) .leaf) (.node [146, 292, 448, 65039, 65145, 65327] 0 .leaf .leaf))) (.node [146, 316, 448, 484, 65031, 65097, 65145, 65175] 0 (.node [146, 316, 448, 466, 65031, 65097, 65145, 65319] 0 (.node [146, 312, 442, 484, 65031, 65097] 0 (.node [146, 300, 448, 65031, 65145, 65327] 0 .leaf .leaf) .leaf) (.node [146, 316, 448, 480, 65031, 65097, 65513] 0 .leaf .leaf)) (.node [146, 316, 448, 65031, 65097, 65513] 0 (.node [146, 316, 448, 65031, 65097, 65129, 65513] 0 (.node [146, 316, 448, 484, 65031, 65103, 65145] 0 .leaf .leaf) .leaf) (.node [146, 316, 448, 65031, 65129, 65513] 0 .leaf .leaf))))) (.node [186, 292, 448, 466, 65031, 65103, 65145] 0 (.node [186, 272, 292, 316, 448, 65031, 65097] 0 (.node [146, 316, 480, 65031, 65097, 65513] 0 (.node [146, 316, 448, 65103, 65145, 65319] 0 (.node [146, 316, 448, 65097, 65145, 65175, 65319] 0 (.node [146, 316, 448, 65097, 65103, 65145, 65319] 0 .leaf .leaf) .leaf) (.node [146, 316, 466, 484, 65031, 65097, 65145] 0 .leaf .leaf)) (.node [186, 210, 292, 316, 448, 65031, 65097] 0 (.node [150, 186, 292, 448, 65031, 65097, 65145] 0 (.node [146, 316, 484, 65031, 65145, 65481] 0 .leaf .leaf) .leaf) (.node [186, 272, 292, 316, 448, 466, 65031, 65097] 0 .leaf .leaf))) (.node [186, 292, 316, 448, 65031, 65097, 65175, 65481] 0 (.node [186, 292, 316, 448, 466, 484, 65031, 65097] 0 (.node [186, 272, 292, 448, 65031, 65097] 0 (.node [186, 272, 292, 448, 466, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [186, 292, 316, 448, 466, 65031, 65097, 65103] 0 .leaf .leaf)) (.node [186, 292, 316, 466, 65031, 65097, 65481] 0 (.node [186, 292, 316, 466, 484, 65031, 65097] 0 (.node [186, 292, 316, 448, 65097, 65103, 65175] 0 .leaf .leaf) .leaf) (.node [186, 292, 448, 466, 65031, 65097, 65145, 65319] 0 .leaf .leaf)))) (.node [186, 292, 448, 65097, 65145, 65175, 65319] 0 (.node [186, 292, 448, 65031, 65041, 65097, 65175] 0 (.node [186, 292, 448, 65031, 65041, 65097, 65145] 0 (.node [186, 292, 448, 65031, 65041, 65097] 0 (.node [186, 292, 448, 484, 65031, 65097, 65145, 65175] 0 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65041, 65097, 65145, 65175] 0 .leaf .leaf)) (.node [186, 292, 448, 65031, 65145, 65175, 65481] 0 (.node [186, 292, 448, 65031, 65103, 65145, 65175] 0 (.node [186, 292, 448, 65031, 65097, 65103, 65145, 65175] 0 .leaf .leaf) .leaf) (.node [186, 292, 448, 65097, 65103, 65145, 65175] 0 .leaf .leaf))) (.node [186, 316, 448, 466, 65031, 65097, 65319] 0 (.node [186, 292, 466, 65031, 65145, 65481] 0 (.node [186, 292, 466, 484, 65031, 65097, 65145] 0 (.node [186, 292, 448, 65103, 65145, 65175] 0 .leaf .leaf) .leaf) (.node [186, 316, 448, 466, 484, 65031, 65097] 0 .leaf .leaf)) (.node [186, 316, 466, 484, 65031, 65097] 0 (.node [186, 316, 448, 65097, 65175, 65319] 0 (.node [186, 316, 448, 484, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [292, 316, 448, 466, 65031, 65097, 65145, 65175] 0 .leaf .leaf))))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit6 : bank6.inspect (pricedAudit minorT minorPairs 5 bank5 hint5)=true := by decide +kernel
theorem safe6 : knownSafe minorT 6 bank6 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ _ safe5 audit6
def tab7 : Blob := (.branch 390 (.branch 195 (.branch 98 (.branch 49 (.branch 25 (.branch 13 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 4404245907094) (.data 7415869848256534)) (.branch 1 (.data 7420432223733383) (.data 14707754728000790))) (.branch 2 (.branch 1 (.data 15895299495037696) (.data 5297307598849)) (.data 9632615260962846))) (.branch 3 (.branch 2 (.branch 1 (.data 4398046513920) (.data 57965147343616)) (.data 97203700203533)) (.branch 2 (.branch 1 (.data 26429935173645) (.data 3940691874941718)) (.data 101361274686720)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 6812581293459584) (.data 14689891208560640)) (.data 15200066964833921)) (.branch 2 (.branch 1 (.data 40265531409) (.data 7416034131017878)) (.data 53675844175233))) (.branch 3 (.branch 2 (.branch 1 (.data 14663087093202944) (.data 6193380470030362)) (.data 12385311348966925)) (.branch 2 (.branch 1 (.data 7349548036915226) (.data 6813371582219021)) (.data 12438574819822999))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7384320138280983) (.data 12947883558962055)) (.data 101195603509249)) (.branch 2 (.branch 1 (.data 6755850412621837) (.data 3940855832854550)) (.data 563403932680209))) (.branch 3 (.branch 2 (.branch 1 (.data 14641103827584525) (.data 7432737258474907)) (.data 97172561807005)) (.branch 2 (.branch 1 (.data 6755811804072704) (.data 14641547062922631)) (.data 119681191200396)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 57214924492173) (.data 14694113924349952)) (.data 57178094518272)) (.branch 2 (.branch 1 (.data 7318355589824512) (.data 6852953717984522)) (.data 118747549617050))) (.branch 3 (.branch 2 (.branch 1 (.data 13049009929455134) (.data 96764573191552)) (.data 16427150442171158)) (.branch 2 (.branch 1 (.data 563293584359436) (.data 7319108800692246)) (.data 790276079617)))))) (.branch 25 (.branch 13 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 15200095444354454) (.data 6290135861906177)) (.branch 1 (.data 15275312376135680) (.data 114768786866317))) (.branch 2 (.branch 1 (.data 7318799292728832) (.data 44192854376577)) (.data 15199648788709389))) (.branch 3 (.branch 2 (.branch 1 (.data 12384898987851776) (.data 894964025499)) (.data 7375524024667035)) (.branch 2 (.branch 1 (.data 15319296385223937) (.data 6756191640439572)) (.data 12385898629122967)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7437886939155340) (.data 14637633481426432)) (.data 115280437054358)) (.branch 2 (.branch 1 (.data 616585553249921) (.data 12385798261325836)) (.data 6852946738495489))) (.branch 3 (.branch 2 (.branch 1 (.data 7437852610658454) (.data 14694636556028801)) (.data 4401592796545)) (.branch 2 (.branch 1 (.data 412633892496) (.data 96764298267542)) (.data 12486503968017174))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 27478784) (.data 14680719842557978)) (.data 15200409813879552)) (.branch 2 (.branch 1 (.data 563883888623644) (.data 43980465127447)) (.data 13067389197731338))) (.branch 3 (.branch 2 (.branch 1 (.data 12486506629516823) (.data 96760513121152)) (.data 7302646540)) (.branch 2 (.branch 1 (.data 14637702209080064) (.data 75219641730688)) (.data 7415109955898240)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 6760247702422426) (.data 4398046512406)) (.data 114390816800794)) (.branch 2 (.branch 1 (.data 6193377496696333) (.data 15204500713242752)) (.data 7318349394480000))) (.branch 3 (.branch 2 (.branch 1 (.data 12482590691197056) (.data 15318842943389709)) (.data 12384902492196109)) (.branch 2 (.branch 1 (.data 563399874756615) (.data 14734249330691456)) (.data 12947854859437599))))))) (.branch 49 (.branch 25 (.branch 13 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 14637461976220544) (.data 12947851640325638)) (.branch 1 (.data 7323503412055296) (.data 7432705851968256))) (.branch 2 (.branch 1 (.data 14755892721567232) (.data 3490039446)) (.data 101605263492609))) (.branch 3 (.branch 2 (.branch 1 (.data 12499288496275479) (.data 243766870028)) (.data 12953177640927255)) (.branch 2 (.branch 1 (.data 5297307815296) (.data 118747256015750)) (.data 7319242750197786)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7372057182912512) (.data 48384713345920)) (.data 12385798530188800)) (.branch 2 (.branch 1 (.data 14733902516273303) (.data 900636722828)) (.data 5188635282816))) (.branch 3 (.branch 2 (.branch 1 (.data 563400174567430) (.data 6852159430115328)) (.data 26428546482202)) (.branch 2 (.branch 1 (.data 5328724823322) (.data 57174908734848)) (.data 7432702093788813))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 14738785118389504) (.data 567355275395200)) (.data 6755399709853334)) (.branch 2 (.branch 1 (.data 7318796125601805) (.data 101951517966359)) (.data 101914528399360))) (.branch 3 (.branch 2 (.branch 1 (.data 13049897378909594) (.data 6246022527762442)) (.data 12411493413142554)) (.branch 2 (.branch 1 (.data 7415140777459713) (.data 7319111260442010)) (.data 15200103505593984)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 96764317515789) (.data 97203756911894)) (.data 12947853492290432)) (.branch 2 (.branch 1 (.data 3489663744) (.data 14694766746796043)) (.data 12482415402860544))) (.branch 3 (.branch 2 (.branch 1 (.data 53332247168384) (.data 15878013103115020)) (.data 7437337223400204)) (.branch 2 (.branch 1 (.data 12385311292147351) (.data 7318389928607757)) (.data 14637462005907457)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12442526477025293) (.data 15864654928545408)) (.data 6813027997319190)) (.branch 2 (.branch 1 (.data 620917831352448) (.data 4404267110016)) (.data 15762639276048410))) (.branch 3 (.branch 2 (.branch 1 (.data 14756373757886487) (.data 16383479195387542)) (.data 450221212443)) (.branch 2 (.branch 1 (.data 12504402145314843) (.data 3430483314969984)) (.data 123179697702551)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 4398046969857) (.data 14689482597157787)) (.data 6759797756362907)) (.branch 2 (.branch 1 (.data 101911032236955) (.data 4508928876838918)) (.data 70372261481229))) (.branch 3 (.branch 2 (.branch 1 (.data 677711507259414) (.data 114761583132673)) (.data 101948846362006)) (.branch 2 (.branch 1 (.data 6813020770814875) (.data 7318803050841601)) (.data 13019118007700379))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 57182148300183) (.data 14637628399815437)) (.data 12948742336593932)) (.branch 2 (.branch 1 (.data 14694835512413440) (.data 7415862332425750)) (.data 5630257113792513))) (.branch 3 (.branch 2 (.branch 1 (.data 6756395899079564) (.data 118747256245021)) (.data 13005478319623553)) (.branch 2 (.branch 1 (.data 6197637808131351) (.data 6852159969087117)) (.data 677511285456896)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 14756239865038989) (.data 6870202306268032)) (.data 7375530175676550)) (.branch 2 (.branch 1 (.data 14694285710458893) (.data 119681948503323)) (.data 13018670312050061))) (.branch 3 (.branch 2 (.branch 1 (.data 6812581354653334) (.data 119200108872475)) (.data 7319105357398043)) (.branch 2 (.branch 1 (.data 101911313713926) (.data 6756294675398656)) (.data 4781943210010)))))))) (.branch 98 (.branch 49 (.branch 25 (.branch 13 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 14733455814495515) (.data 7438027853299712)) (.branch 1 (.data 12389302955052416) (.data 97176373968896))) (.branch 2 (.branch 1 (.data 14694635259559958) (.data 3544549398)) (.data 7415113399354637))) (.branch 3 (.branch 2 (.branch 1 (.data 7376457886092049) (.data 14636698788955776)) (.data 4432421355520)) (.branch 2 (.branch 1 (.data 15256823347381919) (.data 15274415533427469)) (.data 14637148688877184)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 14636698850151296) (.data 4403998592268)) (.data 97554572443674)) (.branch 2 (.branch 1 (.data 12482074514769920) (.data 57934054688384)) (.data 118754290027399))) (.branch 3 (.branch 2 (.branch 1 (.data 7437888535251712) (.data 6808179220791318)) (.data 16427116090721793)) (.branch 2 (.branch 1 (.data 6852156521283585) (.data 5153988381466)) (.data 14637118402232320))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 15200095419337494) (.data 12499797940571035)) (.data 682594052081280)) (.branch 2 (.branch 1 (.data 12948745503114880) (.data 4404488965000)) (.data 92366275020416))) (.branch 3 (.branch 2 (.branch 1 (.data 6755819865505946) (.data 12952254013688583)) (.data 563713170148736)) (.branch 2 (.branch 1 (.data 7319242748035079) (.data 12455270940691841)) (.data 4401536173568)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 343599677467) (.data 14755898941883136)) (.data 96763224524439)) (.branch 2 (.branch 1 (.data 12948779919474694) (.data 57181852421523)) (.data 12948612147675148))) (.branch 3 (.branch 2 (.branch 1 (.data 12948295662128406) (.data 14637491210782230)) (.data 15318437660412672)) (.branch 2 (.branch 1 (.data 691283576604300) (.data 14756202005563008)) (.data 13062411275732499)))))) (.branch 25 (.branch 13 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 15297333524907649) (.data 5748659106889728)) (.branch 1 (.data 5748250307149847) (.data 57178094305302))) (.branch 2 (.branch 1 (.data 14689481252882077) (.data 123152573236096)) (.data 15200103485064844))) (.branch 3 (.branch 2 (.branch 1 (.data 114802114645261) (.data 1686)) (.data 58108250425344)) (.branch 2 (.branch 1 (.data 385253117206) (.data 3941103329869824)) (.data 14667485171515421)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 930934587392) (.data 6760353203666970)) (.data 6874561966525184)) (.branch 2 (.branch 1 (.data 563402852716182) (.data 26395554285206)) (.data 101607652311040))) (.branch 3 (.branch 2 (.branch 1 (.data 15300809745173533) (.data 15200061105373325)) (.data 27624859)) (.branch 2 (.branch 1 (.data 27265819) (.data 562956932744721)) (.data 1689743268184087))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 6870504567115031) (.data 6857004679267968)) (.data 53670179767820)) (.branch 2 (.branch 1 (.data 7319108557571595) (.data 9622932772882071)) (.data 9007443051204123))) (.branch 3 (.branch 2 (.branch 1 (.data 96761318230785) (.data 15200407879945484)) (.data 119193934495767)) (.branch 2 (.branch 1 (.data 446689181718) (.data 12481663536106753)) (.data 7318803365333915)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7367521401441152) (.data 3248688397)) (.data 377957322112)) (.branch 2 (.branch 1 (.data 3490106752) (.data 452850929051)) (.data 15200549129440663))) (.branch 3 (.branch 2 (.branch 1 (.data 3328) (.data 212389429389)) (.data 4403952287872)) (.branch 2 (.branch 1 (.data 123560840757248) (.data 6760247387848705)) (.data 119200912165655))))))) (.branch 49 (.branch 25 (.branch 13 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 15204840552531597) (.data 3377703256342541)) (.branch 1 (.data 119510954688534) (.data 57179168490368))) (.branch 2 (.branch 1 (.data 12947848929165335) (.data 14738613262614528)) (.data 7322747487143309))) (.branch 3 (.branch 2 (.branch 1 (.data 115276922439190) (.data 12948748233605146)) (.data 101503008458252)) (.branch 2 (.branch 1 (.data 14689481313700748) (.data 15199654673140992)) (.data 96764002926592)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 52783805890560) (.data 5683073614103450)) (.data 16369533409298065)) (.branch 2 (.branch 1 (.data 797309927451) (.data 12499248241180679)) (.data 15314929960009728))) (.branch 3 (.branch 2 (.branch 1 (.data 118747256243712) (.data 115276968363661)) (.data 9570149501976711)) (.branch 2 (.branch 1 (.data 13049424662186752) (.data 57937500307607)) (.data 7393123166963227))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 49134482492800) (.data 6755399441352214)) (.data 7036158109)) (.branch 2 (.branch 1 (.data 6826561949302784) (.data 567355275332891)) (.data 7437993493580544))) (.branch 3 (.branch 2 (.branch 1 (.data 5325761544204) (.data 15762600575028506)) (.data 446725278464)) (.branch 2 (.branch 1 (.data 4405352991501) (.data 314574349)) (.data 12504058547929111)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 48756471203483) (.data 4610137833495)) (.data 101948611463936)) (.branch 2 (.branch 1 (.data 418547519127) (.data 9060010173038592)) (.data 128436756761984))) (.branch 3 (.branch 2 (.branch 1 (.data 127546865962368) (.data 14641104666673302)) (.data 13062198433893143)) (.branch 2 (.branch 1 (.data 563362327284489) (.data 568104182613504)) (.data 15318780981035034)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12438431762219021) (.data 12486981757961494)) (.data 14738307571615373)) (.branch 2 (.branch 1 (.data 9601351340625307) (.data 118750772725132)) (.data 12504436505054107))) (.branch 3 (.branch 2 (.branch 1 (.data 14760600030887963) (.data 4401295003034)) (.data 14694636555977473)) (.branch 2 (.branch 1 (.data 12948604842935703) (.data 53329849761792)) (.data 123145317416960)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 6857313942193792) (.data 7437099871947137)) (.data 57937544792858)) (.branch 2 (.branch 1 (.data 4037409964738176) (.data 12442283255267469)) (.data 15243841567197965))) (.branch 3 (.branch 2 (.branch 1 (.data 616656103919117) (.data 611781343364763)) (.data 12948295605306907)) (.branch 2 (.branch 1 (.data 12438091365090688) (.data 97687957407232)) (.data 114765016088599))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7394011417411725) (.data 13067149490785181)) (.data 115105171768960)) (.branch 2 (.branch 1 (.data 15199654702481435) (.data 7415140777640064)) (.data 6874146722398208))) (.branch 3 (.branch 2 (.branch 1 (.data 664112270950401) (.data 900659875223)) (.data 57181609328640)) (.branch 2 (.branch 1 (.data 12486061320421402) (.data 633868453612822)) (.data 53704594228497)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 6852162369880086) (.data 15200034241071891)) (.data 6813329959947547)) (.branch 2 (.branch 1 (.data 7302661787) (.data 15319153804053275)) (.data 101189429497245))) (.branch 3 (.branch 2 (.branch 1 (.data 12486506654829837) (.data 9667664832300544)) (.data 12947848983642267)) (.branch 2 (.branch 1 (.data 3378458642089627) (.data 12948784480878614)) (.data 7323506845106193))))))))) (.branch 195 (.branch 98 (.branch 49 (.branch 25 (.branch 13 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 6781788016266113) (.data 7318356388478976)) (.branch 1 (.data 12482590690770970) (.data 932322689036))) (.branch 2 (.branch 1 (.data 790330821527) (.data 3378627433463808)) (.data 12500175952463361))) (.branch 3 (.branch 2 (.branch 1 (.data 14733455837367069) (.data 5291427171072)) (.data 7433702015975424)) (.branch 2 (.branch 1 (.data 7319107481585293) (.data 682109572432022)) (.data 7375970678030359)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 52818704959899) (.data 13018223578893974)) (.data 6813467445035035)) (.branch 2 (.branch 1 (.data 15199654696290305) (.data 14637492599160832)) (.data 12500175931051661))) (.branch 3 (.branch 2 (.branch 1 (.data 5960318988) (.data 3940689996090752)) (.data 12947890316361728)) (.branch 2 (.branch 1 (.data 53674231465600) (.data 664112002859158)) (.data 755914244118))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 115112103054081) (.data 3993433211600909)) (.data 562950221971456)) (.branch 2 (.branch 1 (.data 5931204634) (.data 15199690349874573)) (.data 12442485953399564))) (.branch 3 (.branch 2 (.branch 1 (.data 13063097424217728) (.data 9606096788393244)) (.data 96761318654080)) (.branch 2 (.branch 1 (.data 101155069755404) (.data 119194202931200)) (.data 763174797313)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 6979325313) (.data 114796181962774)) (.data 7371922457677056)) (.branch 2 (.branch 1 (.data 758613753869) (.data 15257754573193238)) (.data 13005546177170203))) (.branch 3 (.branch 2 (.branch 1 (.data 12947849205876123) (.data 7318391056714522)) (.data 12385352899627904)) (.branch 2 (.branch 1 (.data 119506659706496) (.data 9571042616331019)) (.data 13067529803008922)))))) (.branch 25 (.branch 13 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 7319105355074443) (.data 7366735153859850)) (.branch 1 (.data 893353197568) (.data 52781136658432))) (.branch 2 (.branch 1 (.data 563366833931776) (.data 6813543133711766)) (.data 15300803835658240))) (.branch 3 (.branch 2 (.branch 1 (.data 27144518811675) (.data 15763354610486144)) (.data 58102318009229)) (.branch 2 (.branch 1 (.data 6289659118223373) (.data 5633902190624795)) (.data 9126738452185100)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 13062644815021696) (.data 7375942490275863)) (.data 52779836194828)) (.branch 2 (.branch 1 (.data 3997824601933450) (.data 15296412744944411)) (.data 15200408194891929))) (.branch 3 (.branch 2 (.branch 1 (.data 101608753364992) (.data 563499736876688)) (.data 12477264126232201)) (.branch 2 (.branch 1 (.data 96760001416960) (.data 16985702359108503)) (.data 933887331072))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 13000625486826253) (.data 101608748746368)) (.data 14637152499615360)) (.branch 2 (.branch 1 (.data 620571255637658) (.data 58073865520794)) (.data 15200579991126156))) (.branch 3 (.branch 2 (.branch 1 (.data 7376417388331030) (.data 7318768691023232)) (.data 7319242747677440)) (.branch 2 (.branch 1 (.data 118750804625025) (.data 7319246237696022)) (.data 7371572656475009)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7433282742403084) (.data 7318349417971840)) (.data 14752014366082688)) (.branch 2 (.branch 1 (.data 563747206938630) (.data 2944)) (.data 268877830))) (.branch 3 (.branch 2 (.branch 1 (.data 14641515353800845) (.data 12433483702390166)) (.data 7419504510369818)) (.branch 2 (.branch 1 (.data 7437857128300544) (.data 15253181261088257)) (.data 97657355763738))))))) (.branch 49 (.branch 25 (.branch 13 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 934753290240) (.data 7420298284859419)) (.branch 1 (.data 3377699775057152) (.data 57180814311424))) (.branch 2 (.branch 1 (.data 115247662759958) (.data 9571083130765340)) (.data 14689929003010843))) (.branch 3 (.branch 2 (.branch 1 (.data 12948612145220992) (.data 7450328694161421)) (.data 6174228492)) (.branch 2 (.branch 1 (.data 6760728736301056) (.data 115105171865626)) (.data 7318761713436288)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 48234518) (.data 115111325255318)) (.data 12384899032173312)) (.branch 2 (.branch 1 (.data 57178151288832) (.data 74803029493248)) (.data 97657624628497))) (.branch 3 (.branch 2 (.branch 1 (.data 52776558560922) (.data 96791420947200)) (.data 790322216982)) (.branch 2 (.branch 1 (.data 12455268036116480) (.data 562951610174731)) (.data 6250520935337357))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 15301806150141456) (.data 594492247788812)) (.data 15296405766048512)) (.branch 2 (.branch 1 (.data 7318355593855105) (.data 7437543383498765)) (.data 412317074944))) (.branch 3 (.branch 2 (.branch 1 (.data 7416005999461132) (.data 14737855469748224)) (.data 3269627136)) (.branch 2 (.branch 1 (.data 12948405664204827) (.data 14689511585992346)) (.data 7371125952610330)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 3941409126090368) (.data 7415522224455692)) (.data 7371125952613248)) (.branch 2 (.branch 1 (.data 3276113537) (.data 12947855954152832)) (.data 12948848360456193))) (.branch 3 (.branch 2 (.branch 1 (.data 3497202891014144) (.data 12389503201627031)) (.data 360454)) (.branch 2 (.branch 1 (.data 790328934400) (.data 16384)) (.data 796448443542)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7375523999121421) (.data 637754620774039)) (.data 6813332644659200)) (.branch 2 (.branch 1 (.data 3378146665562135) (.data 9570561582091158)) (.data 97550787251456))) (.branch 3 (.branch 2 (.branch 1 (.data 6879300714610710) (.data 57593095700480)) (.data 681700430446614)) (.branch 2 (.branch 1 (.data 7437855830228992) (.data 5629747088754305)) (.data 6756327153991702)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 4011018714203670) (.data 14751976006880000)) (.data 7415865867766656)) (.branch 2 (.branch 1 (.data 6197775283175575) (.data 12385654889876887)) (.data 14637151159766294))) (.branch 3 (.branch 2 (.branch 1 (.data 30786380234774) (.data 6809106453545101)) (.data 900381116059)) (.branch 2 (.branch 1 (.data 15318399219829632) (.data 101918286708764)) (.data 7322755273854464))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 34387001367) (.data 14733461718043392)) (.data 418491319831)) (.branch 2 (.branch 1 (.data 16439905643514624) (.data 12389304271636119)) (.data 14636704990235930))) (.branch 3 (.branch 2 (.branch 1 (.data 15252425361442828) (.data 5325805584384)) (.data 16370525546758918)) (.branch 2 (.branch 1 (.data 6874596865392794) (.data 14738300535309964)) (.data 15199654971360903)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12481663280254234) (.data 12486810007505664)) (.data 15200439043981312)) (.branch 2 (.branch 1 (.data 53223503612679) (.data 14637145465995265)) (.data 7376142520929046))) (.branch 3 (.branch 2 (.branch 1 (.data 12442077124280320) (.data 52818704957452)) (.data 620574724343437)) (.branch 2 (.branch 1 (.data 7437096677903757) (.data 115111029476118)) (.data 6192449515323520)))))))) (.branch 97 (.branch 49 (.branch 25 (.branch 13 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 12503653747639834) (.data 6755401366241291)) (.branch 1 (.data 12486297543458839) (.data 893378381440))) (.branch 2 (.branch 1 (.data 3546480640) (.data 5630433153107456)) (.data 7318765255884823))) (.branch 3 (.branch 2 (.branch 1 (.data 15200408146281984) (.data 12469389571919232)) (.data 12978638792527360)) (.branch 2 (.branch 1 (.data 57178142736396) (.data 677299221908224)) (.data 7323646968202880)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 14756342619178637) (.data 1125906886166144)) (.data 206204567562)) (.branch 2 (.branch 1 (.data 13005476142992797) (.data 12385317468684299)) (.data 15200064574065946))) (.branch 3 (.branch 2 (.branch 1 (.data 57178149191693) (.data 7362329859589376)) (.data 12499252748406171)) (.branch 2 (.branch 1 (.data 412365095041) (.data 7437099389173790)) (.data 12500004109291136))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 13049763133915148) (.data 453710872710)) (.data 58068253542039)) (.branch 2 (.branch 1 (.data 562956154699803) (.data 3475214537427712)) (.data 7014973453))) (.branch 3 (.branch 2 (.branch 1 (.data 57624280596481) (.data 15199683102113804)) (.data 13067392420677147)) (.branch 2 (.branch 1 (.data 102086052152982) (.data 563400120126363)) (.data 14693879299394327)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7419511766944518) (.data 12948639471550481)) (.data 3382651038139930)) (.branch 2 (.branch 1 (.data 562953229353116) (.data 15762598989778189)) (.data 53566886838272))) (.branch 3 (.branch 2 (.branch 1 (.data 7371538296933658) (.data 418537032960)) (.data 13063133126393856)) (.branch 2 (.branch 1 (.data 12438087850281856) (.data 97690935377943)) (.data 119503218755077)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 13066596232724480) (.data 7319277432471570)) (.data 12486469583323264)) (.branch 2 (.branch 1 (.data 343624649992) (.data 14659616734629147)) (.data 377957318685))) (.branch 3 (.branch 2 (.branch 1 (.data 26731904140800) (.data 796179922944)) (.data 12412180662258966)) (.branch 2 (.branch 1 (.data 563365539761025) (.data 39620267999232)) (.data 54526848)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 12459665812373516) (.data 6812574102683674)) (.data 606934713501324)) (.branch 2 (.branch 1 (.data 53742120471820) (.data 14637628395636736)) (.data 12385277226108416))) (.branch 3 (.branch 2 (.branch 1 (.data 12499254090137600) (.data 114353560880795)) (.data 761820038784)) (.branch 2 (.branch 1 (.data 620131592178972) (.data 12948302880312576)) (.data 4849286512662))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 9570155134912150) (.data 15199648742375553)) (.data 52779802429594)) (.branch 2 (.branch 1 (.data 115249567402765) (.data 12947855102722061)) (.data 15296852442220058))) (.branch 3 (.branch 2 (.branch 1 (.data 12438087906905344) (.data 563334130697878)) (.data 6870504848081792)) (.branch 2 (.branch 1 (.data 13005957445451802) (.data 664142335919639)) (.data 6870642320411419)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 53677159301911) (.data 14733463059957376)) (.data 3221227148)) (.branch 2 (.branch 1 (.data 12947854880407574) (.data 96760244682752)) (.data 97656565582602))) (.branch 3 (.branch 2 (.branch 1 (.data 12385654889725952) (.data 6755399496011008)) (.data 12952250196787341)) (.branch 2 (.branch 1 (.data 7345081539365773) (.data 114349257526028)) (.data 4816294120321))))))) (.branch 49 (.branch 25 (.branch 13 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 15256823347298305) (.data 12947855157234957)) (.branch 1 (.data 7318349451200134) (.data 97169376185613))) (.branch 2 (.branch 1 (.data 15200545050460310) (.data 634217983659392)) (.data 53223280871040))) (.branch 3 (.branch 2 (.branch 1 (.data 57174627716509) (.data 27178608018304)) (.data 7345637201120012)) (.branch 2 (.branch 1 (.data 114352477014912) (.data 15200576455673345)) (.data 563396630234624)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7371160605949969) (.data 101601746812941)) (.data 759192569356)) (.branch 2 (.branch 1 (.data 97690669450892) (.data 7375936316001536)) (.data 97512937488512))) (.branch 3 (.branch 2 (.branch 1 (.data 587651353856) (.data 119503195211264)) (.data 9104712192425996)) (.branch 2 (.branch 1 (.data 12385654914682135) (.data 96798630956928)) (.data 2282593146277270))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 5154229192321) (.data 15296446301470870)) (.data 115249577885836)) (.branch 2 (.branch 1 (.data 275167693697) (.data 677711775711360)) (.data 14755453024288795))) (.branch 3 (.branch 2 (.branch 1 (.data 17007694146029191) (.data 12947883321986432)) (.data 119640669816209)) (.branch 2 (.branch 1 (.data 13045505211074059) (.data 6174162956)) (.data 563156112017024)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 15200404656901403) (.data 12385351585071104)) (.data 119503195589888)) (.branch 2 (.branch 1 (.data 9570156455922432) (.data 563293578069276)) (.data 15200095446237184))) (.branch 3 (.branch 2 (.branch 1 (.data 12390193921264411) (.data 5962203149)) (.data 118753430011930)) (.branch 2 (.branch 1 (.data 12442485897248768) (.data 26)) (.data 12384904883307290)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 14637460608893068) (.data 446972658944)) (.data 71268005055236)) (.branch 2 (.branch 1 (.data 124078922924054) (.data 12948642749169686)) (.data 7432701556555788))) (.branch 3 (.branch 2 (.branch 1 (.data 349551201671) (.data 14637145514213376)) (.data 931259434496)) (.branch 2 (.branch 1 (.data 12385826744830870) (.data 14738787504934272)) (.data 7441494722399104)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7433632516325399) (.data 999680901120)) (.data 71265373144704)) (.branch 2 (.branch 1 (.data 97205635956749) (.data 790544941085)) (.data 57964901695504))) (.branch 3 (.branch 2 (.branch 1 (.data 7318349440812699) (.data 6755846163793549)) (.data 57174632123776)) (.branch 2 (.branch 1 (.data 6812615680475137) (.data 6755399495581696)) (.data 114356459621147))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 15815382290153601) (.data 7318355568871059)) (.data 15301216129190669)) (.branch 2 (.branch 1 (.data 15204050056265728) (.data 40030999776139)) (.data 6852156464499456))) (.branch 3 (.branch 2 (.branch 1 (.data 49136082995968) (.data 6755852077780224)) (.data 13005027044343820)) (.branch 2 (.branch 1 (.data 6192861850632192) (.data 7349582690471168)) (.data 15763048887683840)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 7446311014190491) (.data 119163062324608)) (.data 7437099932434454)) (.branch 2 (.branch 1 (.data 7433045449654272) (.data 119163867825815)) (.data 7322994993450240))) (.branch 3 (.branch 2 (.branch 1 (.data 15199854928429057) (.data 896897385985)) (.data 550026772608)) (.branch 2 (.branch 1 (.data 12434239559765376) (.data 14663499412504583)) (.data 13))))))))))
def hint7 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab7 (0 + ((h*858592090+1558853856)%4294967291)%2075)) ^^^ (grab tab7 (2075 + ((h*2070051003+2282239685)%4294967291)%2075)) ^^^ (grab tab7 (4150 + ((h*4083917502+1311234912)%4294967291)%2075))) 0
def bank7 : Cache := (.node [56, 146, 292, 448, 65031, 65097, 65099, 65483] 0 (.node [56, 96, 146, 292, 448, 65031, 65097] 0 (.node [16, 64, 186, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 420, 448, 65031, 65097] 0 (.node [4, 56, 64, 146, 448, 65097, 65319] 0 (.node [4, 16, 56, 64, 146, 292, 448, 65031, 65097] 0 (.node [2, 56, 292, 448, 65097, 65175, 65481] 0 (.node [2, 56, 64, 292, 448, 65097, 65175] 0 (.node [2, 56, 64, 146, 292, 65031, 65481] 0 .leaf .leaf) .leaf) (.node [4, 8, 146, 292, 448, 65031, 65145] 0 (.node [4, 8, 56, 146, 448, 65097, 65319] 0 .leaf .leaf) .leaf)) (.node [4, 16, 186, 292, 448, 65031, 65097] 0 (.node [4, 16, 56, 146, 448, 65097, 65319] 0 (.node [4, 16, 56, 146, 292, 448, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 64, 146, 292, 65031, 65481] 0 (.node [4, 56, 64, 146, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf))) (.node [4, 56, 146, 292, 448, 65031, 65145, 65481] 0 (.node [4, 56, 146, 186, 292, 448, 65031, 65097, 65481] 0 (.node [4, 56, 128, 292, 466, 65031, 65097] 0 (.node [4, 56, 128, 146, 448, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 448, 466, 65031, 65097, 65145] 0 (.node [4, 56, 146, 186, 448, 65097, 65319] 0 .leaf .leaf) .leaf)) (.node [4, 56, 146, 292, 466, 65031, 65097, 65481] 0 (.node [4, 56, 146, 292, 448, 65097, 65159] 0 (.node [4, 56, 146, 292, 448, 65039, 65097] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 300, 448, 65031, 65097] 0 .leaf .leaf)))) (.node [16, 56, 64, 146, 292, 65031, 65481] 0 (.node [8, 146, 292, 448, 65031, 65145, 65319] 0 (.node [4, 56, 146, 448, 65097, 65319, 65481] 0 (.node [4, 56, 146, 448, 65097, 65145, 65319] 0 (.node [4, 56, 146, 448, 466, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [4, 146, 186, 292, 448, 65031, 65097, 65145] 0 (.node [4, 56, 186, 292, 448, 466, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [12, 56, 146, 292, 448, 65031, 65097] 0 (.node [12, 56, 146, 292, 316, 448, 65031, 65097, 65103] 0 (.node [12, 56, 146, 292, 316, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [16, 56, 64, 146, 292, 448, 65031, 65097, 65319] 0 (.node [12, 56, 146, 292, 448, 65031, 65097, 65103] 0 .leaf .leaf) .leaf))) (.node [16, 56, 146, 292, 448, 65097, 65103, 65319] 0 (.node [16, 56, 146, 292, 448, 65025, 65103] 0 (.node [16, 56, 146, 292, 448, 484, 65031, 65097, 65103] 0 (.node [16, 56, 146, 256, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 448, 65031, 65103, 65481] 0 (.node [16, 56, 146, 292, 448, 65031, 65097, 65319, 65481] 0 .leaf .leaf) .leaf)) (.node [16, 56, 292, 402, 448, 65031, 65097] 0 (.node [16, 56, 146, 448, 484, 65031, 65097, 65319] 0 (.node [16, 56, 146, 292, 484, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [16, 56, 292, 448, 65031, 65097, 65171] 0 .leaf .leaf))))) (.node [56, 64, 146, 292, 448, 65031, 65099] 0 (.node [20, 56, 146, 292, 448, 65031, 65097, 65175] 0 (.node [16, 186, 292, 448, 65031, 65097, 65103] 0 (.node [16, 186, 256, 292, 448, 65031, 65097] 0 (.node [16, 146, 292, 448, 65031, 65081, 65097] 0 (.node [16, 146, 292, 312, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [16, 186, 292, 448, 65025, 65031, 65097] 0 (.node [16, 186, 292, 448, 484, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [20, 56, 146, 292, 316, 448, 65031, 65097] 0 (.node [16, 186, 292, 448, 65031, 65097, 65481] 0 (.node [16, 186, 292, 448, 65031, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [20, 56, 146, 292, 448, 65031, 65097] 0 (.node [20, 56, 146, 292, 316, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf))) (.node [56, 60, 146, 292, 448, 65031, 65097, 65149] 0 (.node [32, 146, 316, 448, 65031, 65097, 65481] 0 (.node [32, 64, 146, 316, 448, 65031, 65097] 0 (.node [32, 56, 64, 146, 292, 65031, 65481] 0 .leaf .leaf) .leaf) (.node [56, 60, 146, 292, 448, 65031, 65097, 65145] 0 (.node [56, 60, 146, 292, 448, 466, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 64, 146, 292, 316, 448, 65031, 65097, 65175] 0 (.node [56, 64, 146, 186, 292, 65031, 65481] 0 (.node [56, 64, 146, 186, 292, 448, 65031, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [56, 64, 146, 292, 316, 65031, 65481] 0 .leaf .leaf)))) (.node [56, 66, 146, 292, 448, 65031, 65097, 65103] 0 (.node [56, 64, 146, 292, 65031, 65319, 65481] 0 (.node [56, 64, 146, 292, 450, 65031, 65097] 0 (.node [56, 64, 146, 292, 448, 65097, 65175, 65319] 0 (.node [56, 64, 146, 292, 448, 65031, 65129] 0 .leaf .leaf) .leaf) (.node [56, 64, 146, 292, 65031, 65175, 65481] 0 (.node [56, 64, 146, 292, 480, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 66, 146, 292, 448, 466, 65031, 65097] 0 (.node [56, 64, 186, 292, 448, 65031, 65097, 65175] 0 (.node [56, 64, 146, 316, 448, 65031, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [56, 66, 146, 292, 448, 65031, 65097] 0 (.node [56, 66, 146, 292, 448, 466, 65031, 65097, 65103] 0 .leaf .leaf) .leaf))) (.node [56, 80, 146, 292, 448, 466, 65031, 65097, 65145] 0 (.node [56, 68, 146, 292, 448, 65031, 65097] 0 (.node [56, 68, 146, 292, 448, 484, 65031, 65097, 65103] 0 (.node [56, 68, 146, 292, 448, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 80, 146, 292, 448, 466, 65031, 65097] 0 (.node [56, 68, 146, 292, 448, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)) (.node [56, 96, 146, 292, 448, 484, 65031, 65097] 0 (.node [56, 80, 146, 292, 448, 65031, 65097, 65145] 0 (.node [56, 80, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 96, 146, 292, 448, 484, 65031, 65097, 65145] 0 .leaf .leaf)))))) (.node [56, 146, 292, 316, 466, 484, 65031, 65097] 0 (.node [56, 146, 210, 292, 448, 65031, 65097, 65239] 0 (.node [56, 146, 150, 292, 448, 65031, 65097, 65145] 0 (.node [56, 132, 146, 292, 448, 484, 65031, 65097] 0 (.node [56, 120, 146, 292, 380, 448, 65031, 65097] 0 (.node [56, 120, 146, 292, 316, 448, 65031, 65097] 0 (.node [56, 96, 146, 292, 448, 65031, 65097, 65145] 0 .leaf .leaf) .leaf) (.node [56, 128, 292, 466, 65031, 65097, 65319] 0 (.node [56, 120, 146, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf)) (.node [56, 132, 146, 292, 448, 65031, 65097, 65175] 0 (.node [56, 132, 146, 292, 448, 65031, 65097] 0 (.node [56, 132, 146, 292, 448, 484, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 146, 150, 292, 448, 470, 65031, 65097] 0 (.node [56, 146, 150, 292, 448, 466, 65031, 65097] 0 .leaf .leaf) .leaf))) (.node [56, 146, 186, 292, 448, 65097, 65103, 65319] 0 (.node [56, 146, 186, 292, 448, 65025, 65103] 0 (.node [56, 146, 186, 292, 448, 484, 65031, 65097, 65103] 0 (.node [56, 146, 186, 256, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 448, 65031, 65103, 65481] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65319, 65481] 0 .leaf .leaf) .leaf)) (.node [56, 146, 210, 292, 316, 448, 65031, 65097] 0 (.node [56, 146, 186, 448, 484, 65031, 65097, 65319] 0 (.node [56, 146, 186, 292, 484, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 210, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf)))) (.node [56, 146, 292, 316, 448, 466, 484, 65031, 65097] 0 (.node [56, 146, 292, 308, 448, 484, 65031, 65097] 0 (.node [56, 146, 272, 292, 448, 466, 65031, 65097] 0 (.node [56, 146, 272, 292, 316, 448, 65031, 65097] 0 (.node [56, 146, 272, 292, 316, 448, 466, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 300, 448, 65031, 65097, 65327] 0 (.node [56, 146, 272, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 312, 442, 448, 65031, 65097] 0 (.node [56, 146, 292, 308, 448, 65031, 65097, 65103] 0 (.node [56, 146, 292, 308, 448, 500, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 380, 448, 65031, 65097] 0 (.node [56, 146, 292, 316, 356, 448, 65031, 65097] 0 .leaf .leaf) .leaf))) (.node [56, 146, 292, 316, 448, 65031, 65097, 65175, 65481] 0 (.node [56, 146, 292, 316, 448, 65031, 65095, 65097] 0 (.node [56, 146, 292, 316, 448, 484, 65031, 65097, 65145] 0 (.node [56, 146, 292, 316, 448, 466, 65031, 65097, 65103] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097, 65175, 65471] 0 (.node [56, 146, 292, 316, 448, 65031, 65097, 65103, 65145] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 316, 448, 65031, 65145, 65481] 0 (.node [56, 146, 292, 316, 448, 65031, 65103, 65481] 0 (.node [56, 146, 292, 316, 448, 65031, 65103, 65145] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65097, 65103, 65175] 0 .leaf .leaf))))) (.node [56, 146, 292, 448, 466, 65097, 65103, 65175] 0 (.node [56, 146, 292, 448, 452, 65031, 65097, 65145] 0 (.node [56, 146, 292, 402, 442, 448, 65031, 65097] 0 (.node [56, 146, 292, 356, 380, 448, 65031, 65097] 0 (.node [56, 146, 292, 316, 484, 65031, 65097, 65481] 0 (.node [56, 146, 292, 316, 466, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 380, 448, 65031, 65097] 0 (.node [56, 146, 292, 356, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 450, 65031, 65097, 65483] 0 (.node [56, 146, 292, 442, 448, 65031, 65097] 0 (.node [56, 146, 292, 420, 448, 65031, 65097, 65447] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 452, 470, 65031, 65097] 0 (.node [56, 146, 292, 448, 452, 466, 65031, 65097] 0 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 466, 65031, 65097, 65101] 0 (.node [56, 146, 292, 448, 464, 65031, 65097, 65103] 0 (.node [56, 146, 292, 448, 464, 500, 65031, 65097] 0 (.node [56, 146, 292, 448, 464, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 466, 484, 65031, 65097, 65175] 0 (.node [56, 146, 292, 448, 466, 470, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 466, 65031, 65097, 65145, 65531] 0 (.node [56, 146, 292, 448, 466, 65031, 65097, 65145, 65319] 0 (.node [56, 146, 292, 448, 466, 65031, 65097, 65103, 65175] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 466, 65031, 65103, 65145] 0 .leaf .leaf)))) (.node [56, 146, 292, 448, 500, 65031, 65097] 0 (.node [56, 146, 292, 448, 484, 65031, 65047, 65097] 0 (.node [56, 146, 292, 448, 470, 65031, 65097] 0 (.node [56, 146, 292, 448, 466, 65097, 65175, 65319] 0 (.node [56, 146, 292, 448, 466, 65097, 65103, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 484, 500, 65031, 65097] 0 (.node [56, 146, 292, 448, 480, 65031, 65097, 65513] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 484, 65031, 65097, 65145, 65175] 0 (.node [56, 146, 292, 448, 484, 65031, 65097, 65113] 0 (.node [56, 146, 292, 448, 484, 65031, 65097, 65103, 65519] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 484, 65097, 65103, 65175] 0 (.node [56, 146, 292, 448, 484, 65031, 65103, 65145] 0 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65047, 65097, 65103] 0 (.node [56, 146, 292, 448, 65031, 65041, 65097, 65145] 0 (.node [56, 146, 292, 448, 65031, 65041, 65097] 0 (.node [56, 146, 292, 448, 65031, 65039, 65097, 65327] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65041, 65097, 65175] 0 (.node [56, 146, 292, 448, 65031, 65041, 65097, 65145, 65175] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65095, 65097, 65175] 0 (.node [56, 146, 292, 448, 65031, 65081, 65097, 65211] 0 (.node [56, 146, 292, 448, 65031, 65047, 65097, 65119] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65095, 65097, 65239] 0 .leaf .leaf))))))) (.node [56, 146, 356, 448, 65031, 65097, 65319] 0 (.node [56, 146, 292, 448, 65097, 65159, 65447] 0 (.node [56, 146, 292, 448, 65031, 65101, 65481] 0 (.node [56, 146, 292, 448, 65031, 65097, 65171, 65211] 0 (.node [56, 146, 292, 448, 65031, 65097, 65113, 65119] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65113] 0 (.node [56, 146, 292, 448, 65031, 65097, 65101, 65149] 0 (.node [56, 146, 292, 448, 65031, 65097, 65101, 65145] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65145, 65175] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65119] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65145, 65149] 0 (.node [56, 146, 292, 448, 65031, 65097, 65129, 65513] 0 (.node [56, 146, 292, 448, 65031, 65097, 65119] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65159, 65447] 0 (.node [56, 146, 292, 448, 65031, 65097, 65149] 0 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65483] 0 (.node [56, 146, 292, 448, 65031, 65097, 65239] 0 (.node [56, 146, 292, 448, 65031, 65097, 65211] 0 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65239] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65447] 0 (.node [56, 146, 292, 448, 65031, 65097, 65327] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65099, 65483] 0 (.node [56, 146, 292, 448, 65031, 65099, 65481] 0 (.node [56, 146, 292, 448, 65031, 65097, 65513] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65101, 65145] 0 .leaf .leaf)))) (.node [56, 146, 292, 448, 65039, 65097, 65327] 0 (.node [56, 146, 292, 448, 65031, 65129, 65481] 0 (.node [56, 146, 292, 448, 65031, 65103, 65175, 65481] 0 (.node [56, 146, 292, 448, 65031, 65103, 65145, 65175] 0 (.node [56, 146, 292, 448, 65031, 65103, 65113] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65113, 65481] 0 (.node [56, 146, 292, 448, 65031, 65103, 65391, 65481] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65145, 65275, 65481] 0 (.node [56, 146, 292, 448, 65031, 65145, 65175, 65481] 0 (.node [56, 146, 292, 448, 65031, 65129, 65513] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65039, 65097, 65319] 0 (.node [56, 146, 292, 448, 65031, 65145, 65319, 65481] 0 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65097, 65103, 65145, 65175] 0 (.node [56, 146, 292, 448, 65081, 65103] 0 (.node [56, 146, 292, 448, 65047, 65097, 65319] 0 (.node [56, 146, 292, 448, 65047, 65097, 65103] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65095, 65097, 65319] 0 (.node [56, 146, 292, 448, 65095, 65097, 65175] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65097, 65145, 65175, 65319] 0 (.node [56, 146, 292, 448, 65097, 65103, 65319, 65487] 0 (.node [56, 146, 292, 448, 65097, 65103, 65145, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65097, 65159, 65319] 0 .leaf .leaf))))) (.node [56, 146, 292, 480, 65031, 65097, 65513] 0 (.node [56, 146, 292, 464, 484, 65031, 65097] 0 (.node [56, 146, 292, 448, 65103, 65175, 65481] 0 (.node [56, 146, 292, 448, 65103, 65145, 65175] 0 (.node [56, 146, 292, 448, 65097, 65175, 65319, 65481] 0 (.node [56, 146, 292, 448, 65097, 65175, 65215, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65103, 65171] 0 (.node [56, 146, 292, 448, 65103, 65145, 65319] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 450, 65031, 65097, 65483] 0 (.node [56, 146, 292, 450, 65031, 65097, 65481] 0 (.node [56, 146, 292, 448, 65103, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 452, 65031, 65097, 65481] 0 (.node [56, 146, 292, 452, 466, 65031, 65097] 0 .leaf .leaf) .leaf))) (.node [56, 146, 292, 466, 65031, 65097, 65175, 65481] 0 (.node [56, 146, 292, 466, 484, 65031, 65097, 65145] 0 (.node [56, 146, 292, 466, 484, 65031, 65097, 65103] 0 (.node [56, 146, 292, 464, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 506, 65031, 65097, 65481] 0 (.node [56, 146, 292, 466, 484, 65031, 65097, 65175] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 466, 65031, 65145, 65481] 0 (.node [56, 146, 292, 466, 65031, 65103, 65481] 0 (.node [56, 146, 292, 466, 65031, 65097, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 480, 65031, 65097, 65481] 0 .leaf .leaf)))) (.node [56, 146, 316, 448, 466, 484, 65031, 65097] 0 (.node [56, 146, 300, 448, 65031, 65097, 65327] 0 (.node [56, 146, 292, 484, 65031, 65103, 65481] 0 (.node [56, 146, 292, 484, 65031, 65097, 65481, 65511] 0 (.node [56, 146, 292, 484, 65031, 65097, 65175, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 300, 448, 65031, 65097, 65319] 0 (.node [56, 146, 292, 484, 65031, 65145, 65481] 0 .leaf .leaf) .leaf)) (.node [56, 146, 312, 484, 65031, 65097] 0 (.node [56, 146, 308, 448, 65031, 65097, 65319] 0 (.node [56, 146, 308, 448, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 316, 446, 448, 65031, 65097, 65319] 0 (.node [56, 146, 316, 356, 448, 65031, 65097] 0 .leaf .leaf) .leaf))) (.node [56, 146, 316, 448, 65031, 65097, 65319, 65481] 0 (.node [56, 146, 316, 448, 484, 65031, 65097, 65145] 0 (.node [56, 146, 316, 448, 484, 65031, 65097, 65103] 0 (.node [56, 146, 316, 448, 466, 65031, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 316, 448, 65031, 65097, 65145, 65319] 0 (.node [56, 146, 316, 448, 484, 65031, 65097, 65175] 0 .leaf .leaf) .leaf)) (.node [56, 146, 316, 466, 484, 65031, 65097] 0 (.node [56, 146, 316, 448, 65097, 65175, 65319] 0 (.node [56, 146, 316, 448, 65097, 65103, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 316, 484, 65031, 65097, 65481] 0 .leaf .leaf)))))) (.node [56, 292, 466, 65097, 65159] 0 (.node [56, 186, 292, 448, 65031, 65097, 65175, 65481] 0 (.node [56, 150, 292, 448, 466, 65031, 65097] 0 (.node [56, 146, 448, 484, 65031, 65097, 65319, 65517] 0 (.node [56, 146, 420, 448, 65031, 65097, 65447] 0 (.node [56, 146, 420, 448, 65031, 65097, 65319] 0 (.node [56, 146, 402, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65031, 65097, 65145, 65319] 0 (.node [56, 146, 448, 466, 484, 65031, 65097, 65319] 0 .leaf .leaf) .leaf)) (.node [56, 146, 466, 484, 65031, 65097, 65319] 0 (.node [56, 146, 448, 484, 65097, 65175, 65319] 0 (.node [56, 146, 448, 484, 65097, 65103, 65319] 0 .leaf .leaf) .leaf) (.node [56, 150, 186, 292, 448, 65031, 65097] 0 (.node [56, 146, 484, 65031, 65097, 65319, 65481] 0 .leaf .leaf) .leaf))) (.node [56, 186, 292, 448, 466, 65031, 65097, 65499] 0 (.node [56, 186, 292, 448, 466, 484, 65031, 65097] 0 (.node [56, 186, 292, 402, 448, 65031, 65097] 0 (.node [56, 186, 210, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 186, 292, 448, 466, 65031, 65097, 65319] 0 (.node [56, 186, 292, 448, 466, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)) (.node [56, 186, 292, 448, 65031, 65097, 65171] 0 (.node [56, 186, 292, 448, 65031, 65097, 65103, 65175] 0 (.node [56, 186, 292, 448, 484, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 186, 292, 448, 65031, 65097, 65175, 65463] 0 .leaf .leaf)))) (.node [56, 292, 448, 466, 65031, 65097, 65145, 65175] 0 (.node [56, 292, 316, 448, 466, 65031, 65097, 65175] 0 (.node [56, 186, 292, 466, 484, 65031, 65097] 0 (.node [56, 186, 292, 448, 65097, 65175, 65319] 0 (.node [56, 186, 292, 448, 65097, 65103, 65175] 0 .leaf .leaf) .leaf) (.node [56, 210, 292, 448, 65031, 65097, 65175] 0 (.node [56, 186, 292, 466, 65031, 65097, 65481] 0 .leaf .leaf) .leaf)) (.node [56, 292, 448, 450, 65097, 65175] 0 (.node [56, 292, 420, 466, 65031, 65097] 0 (.node [56, 292, 402, 442, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 292, 448, 466, 65031, 65097, 65103, 65175] 0 (.node [56, 292, 448, 466, 484, 65031, 65097, 65175] 0 .leaf .leaf) .leaf))) (.node [56, 292, 448, 65103, 65171] 0 (.node [56, 292, 448, 65031, 65097, 65171, 65211] 0 (.node [56, 292, 448, 466, 65097, 65175, 65319] 0 (.node [56, 292, 448, 466, 65097, 65103, 65175] 0 .leaf .leaf) .leaf) (.node [56, 292, 448, 65099, 65175] 0 (.node [56, 292, 448, 65097, 65099, 65175] 0 .leaf .leaf) .leaf)) (.node [56, 292, 466, 65031, 65097, 65159] 0 (.node [56, 292, 466, 484, 65031, 65097, 65175] 0 (.node [56, 292, 450, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 292, 466, 65031, 65097, 65175, 65481] 0 .leaf .leaf))))) (.node [146, 292, 312, 442, 448, 65031, 65097] 0 (.node [146, 186, 292, 316, 448, 65031, 65097, 65481] 0 (.node [120, 146, 186, 292, 448, 65031, 65097] 0 (.node [60, 146, 186, 292, 448, 65031, 65097] 0 (.node [56, 420, 466, 65031, 65097] 0 (.node [56, 402, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [64, 146, 186, 292, 316, 448, 65031, 65097] 0 (.node [60, 146, 292, 448, 65031, 65097, 65145] 0 .leaf .leaf) .leaf)) (.node [146, 186, 292, 316, 448, 484, 65031, 65097] 0 (.node [146, 186, 292, 312, 448, 65031, 65097] 0 (.node [120, 146, 292, 316, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [146, 186, 292, 316, 448, 65031, 65097, 65343] 0 (.node [146, 186, 292, 316, 448, 65031, 65097, 65103] 0 .leaf .leaf) .leaf))) (.node [146, 186, 292, 448, 65031, 65103, 65145] 0 (.node [146, 186, 292, 448, 65031, 65097, 65103, 65145] 0 (.node [146, 186, 292, 448, 65031, 65081, 65097] 0 (.node [146, 186, 292, 448, 484, 65031, 65097, 65145] 0 .leaf .leaf) .leaf) (.node [146, 186, 292, 448, 65031, 65097, 65145, 65529] 0 (.node [146, 186, 292, 448, 65031, 65097, 65145, 65319] 0 .leaf .leaf) .leaf)) (.node [146, 186, 316, 448, 65031, 65097, 65319] 0 (.node [146, 186, 316, 448, 484, 65031, 65097] 0 (.node [146, 186, 292, 448, 65031, 65145, 65481] 0 .leaf .leaf) .leaf) (.node [146, 292, 300, 448, 65031, 65145] 0 .leaf .leaf)))) (.node [146, 312, 484, 65031, 65097] 0 (.node [146, 292, 316, 448, 65031, 65145, 65481] 0 (.node [146, 292, 316, 448, 65031, 65097, 65103, 65145] 0 (.node [146, 292, 316, 448, 484, 65031, 65097, 65145] 0 (.node [146, 292, 316, 448, 466, 65031, 65097, 65145] 0 .leaf .leaf) .leaf) (.node [146, 292, 316, 448, 65031, 65103, 65145] 0 (.node [146, 292, 316, 448, 65031, 65097, 65145, 65175] 0 .leaf .leaf) .leaf)) (.node [146, 292, 448, 65039, 65145] 0 (.node [146, 292, 448, 65031, 65081, 65097, 65211] 0 (.node [146, 292, 448, 65031, 65039, 65145] 0 .leaf .leaf) .leaf) (.node [146, 300, 448, 65031, 65145] 0 (.node [146, 292, 448, 65081, 65103] 0 .leaf .leaf) .leaf))) (.node [146, 316, 480, 65031, 65097] 0 (.node [146, 316, 448, 65031, 65097, 65129] 0 (.node [146, 316, 448, 484, 65031, 65097, 65145] 0 (.node [146, 316, 448, 480, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [146, 316, 448, 65031, 65129] 0 (.node [146, 316, 448, 65031, 65097, 65145, 65319] 0 .leaf .leaf) .leaf)) (.node [186, 292, 448, 466, 65031, 65097, 65145] 0 (.node [186, 292, 316, 448, 65031, 65097, 65175] 0 (.node [186, 292, 316, 448, 466, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65097, 65145, 65175] 0 .leaf .leaf))))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit7 : bank7.inspect (pricedAudit minorT minorPairs 6 bank6 hint6)=true := by decide +kernel
theorem safe7 : knownSafe minorT 7 bank7 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 _ _ _ safe6 audit7
def tab8 : Blob := (.branch 35 (.branch 18 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 6759804783558678) (.data 52782518619392)) (.data 12948639251267584)) (.branch 1 (.data 7437993493137051) (.data 15301697434125952))) (.branch 2 (.branch 1 (.data 15204052742701068) (.data 41366539163)) (.branch 1 (.data 52783563001216) (.data 562950010424705)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 12948639257398157) (.data 6813370493894682)) (.data 893355296283)) (.branch 1 (.data 13001388380409101) (.data 678198736061964))) (.branch 2 (.branch 1 (.data 101162106126349) (.data 563747502440449)) (.branch 1 (.data 13000625803493526) (.data 15319193519931405))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 620131805824512) (.data 15199654696635148)) (.data 6812581079990272)) (.branch 1 (.data 96791382982668) (.data 562957228821260))) (.branch 2 (.branch 1 (.data 57628260925568) (.data 15257720190304279)) (.branch 1 (.data 14689478595575820) (.data 6874149945788054)))) (.branch 4 (.branch 2 (.branch 1 (.data 7318356420362267) (.data 15199648790626304)) (.branch 1 (.data 567348293533824) (.data 13045059635119617))) (.branch 2 (.branch 1 (.data 6755406420575767) (.data 7319280385474583)) (.branch 1 (.data 4432408559629) (.data 12442974182965403)))))) (.branch 17 (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 620880527050390) (.data 101161290271638)) (.data 12499282867260800)) (.branch 1 (.data 14755446101591706) (.data 14637489119989146))) (.branch 2 (.branch 1 (.data 6856561758994455) (.data 7318796071078796)) (.branch 1 (.data 114799422111766) (.data 6870679853137920)))) (.branch 4 (.branch 2 (.branch 1 (.data 5191568982042) (.data 52814435221645)) (.branch 1 (.data 13062610482315415) (.data 119537531879451))) (.branch 2 (.branch 1 (.data 13049454219591820) (.data 115105148702093)) (.branch 1 (.data 755960400795) (.data 893380889879))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 7437515946903040) (.data 118747526712192)) (.data 37849402647)) (.branch 1 (.data 12443001349472411) (.data 7323678429891354))) (.branch 2 (.branch 1 (.data 15314038487515137) (.data 755914686477)) (.branch 1 (.data 563711775784973) (.data 7416003260599564)))) (.branch 4 (.branch 2 (.branch 1 (.data 7318769007528727) (.data 7433495051783552)) (.branch 1 (.data 893353394176) (.data 927712937472))) (.branch 2 (.branch 1 (.data 12385317522767872) (.data 13000628976700288)) (.branch 1 (.data 6857310425251862) (.data 5905581568)))))))
def hint8 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab8 (0 + ((h*2707662145+60863798)%4294967291)%183)) ^^^ (grab tab8 (183 + ((h*2580646480+1919814386)%4294967291)%183)) ^^^ (grab tab8 (366 + ((h*23528515+3994411368)%4294967291)%183))) 0
def bank8 : Cache := (.node [56, 146, 292, 448, 466, 65031, 65097, 65243] 0 (.node [56, 146, 150, 292, 448, 65031, 65097] 0 (.node [16, 56, 146, 292, 448, 65025, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 466, 65031, 65097] 0 (.node [4, 16, 56, 146, 292, 448, 65031, 65097] 0 (.node [2, 56, 292, 448, 65097, 65175] 0 (.node [2, 56, 146, 292, 448, 65031, 65097, 65481] 0 (.node [2, 56, 64, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 8, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)) (.node [4, 56, 128, 146, 292, 448, 65031, 65097] 0 (.node [4, 56, 64, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [4, 56, 146, 186, 292, 448, 65031, 65097] 0 .leaf .leaf))) (.node [8, 146, 292, 448, 65031, 65145] 0 (.node [4, 56, 146, 448, 65097, 65319] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65481] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65145] 0 .leaf .leaf) .leaf) (.node [8, 56, 146, 292, 448, 65031, 65097, 65319] 0 .leaf .leaf)) (.node [16, 56, 146, 256, 292, 448, 65031, 65097] 0 (.node [16, 56, 64, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [16, 56, 146, 292, 448, 484, 65031, 65097] 0 .leaf .leaf)))) (.node [56, 64, 146, 186, 292, 448, 65031, 65097] 0 (.node [32, 56, 64, 146, 292, 448, 65031, 65097] 0 (.node [16, 56, 146, 292, 448, 65031, 65097, 65481] 0 (.node [16, 56, 146, 292, 448, 65031, 65097, 65319] 0 (.node [16, 56, 146, 292, 448, 65031, 65097, 65103] 0 .leaf .leaf) .leaf) (.node [16, 186, 292, 448, 65031, 65097] 0 .leaf .leaf)) (.node [32, 146, 316, 448, 65031, 65097] 0 (.node [32, 56, 146, 292, 448, 65031, 65097, 65481] 0 .leaf .leaf) (.node [56, 60, 146, 292, 448, 65031, 65097] 0 .leaf .leaf))) (.node [56, 64, 146, 292, 65031, 65481] 0 (.node [56, 64, 146, 292, 448, 65031, 65097, 65175] 0 (.node [56, 64, 146, 292, 316, 448, 65031, 65097] 0 .leaf .leaf) (.node [56, 64, 146, 292, 448, 65031, 65097, 65319] 0 .leaf .leaf)) (.node [56, 128, 146, 292, 448, 65031, 65097, 65319] 0 (.node [56, 120, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [56, 128, 292, 466, 65031, 65097] 0 .leaf .leaf))))) (.node [56, 146, 292, 316, 448, 65031, 65097, 65145] 0 (.node [56, 146, 292, 300, 448, 65031, 65097] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65319] 0 (.node [56, 146, 186, 292, 448, 65025, 65031, 65097] 0 (.node [56, 146, 186, 292, 448, 484, 65031, 65097] 0 (.node [56, 146, 186, 256, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 448, 65031, 65097, 65103] 0 .leaf .leaf)) (.node [56, 146, 210, 292, 448, 65031, 65097] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65481] 0 .leaf .leaf) (.node [56, 146, 256, 484, 65031, 65097] 0 .leaf .leaf))) (.node [56, 146, 292, 316, 448, 466, 65031, 65097] 0 (.node [56, 146, 292, 316, 438, 448, 65031, 65097] 0 (.node [56, 146, 292, 312, 448, 65031, 65097] 0 (.node [56, 146, 292, 308, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 446, 448, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 316, 448, 65031, 65087, 65097] 0 (.node [56, 146, 292, 316, 448, 484, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097, 65103] 0 .leaf .leaf)))) (.node [56, 146, 292, 448, 452, 65031, 65097] 0 (.node [56, 146, 292, 402, 448, 65031, 65097] 0 (.node [56, 146, 292, 316, 448, 65031, 65097, 65481] 0 (.node [56, 146, 292, 316, 448, 65031, 65097, 65343] 0 (.node [56, 146, 292, 316, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 356, 448, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 438, 448, 65031, 65097, 65175] 0 (.node [56, 146, 292, 420, 448, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 448, 450, 65031, 65097] 0 .leaf .leaf))) (.node [56, 146, 292, 448, 466, 506, 65031, 65097] 0 (.node [56, 146, 292, 448, 466, 484, 65031, 65097] 0 (.node [56, 146, 292, 448, 464, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 448, 466, 504, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 466, 65031, 65097, 65145] 0 (.node [56, 146, 292, 448, 466, 65031, 65097, 65103] 0 .leaf .leaf) (.node [56, 146, 292, 448, 466, 65031, 65097, 65175] 0 .leaf .leaf)))))) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65215] 0 (.node [56, 146, 292, 448, 65031, 65097, 65099] 0 (.node [56, 146, 292, 448, 484, 65031, 65097, 65511] 0 (.node [56, 146, 292, 448, 484, 65031, 65097, 65145] 0 (.node [56, 146, 292, 448, 480, 65031, 65097] 0 (.node [56, 146, 292, 448, 466, 65031, 65097, 65499] 0 (.node [56, 146, 292, 448, 466, 65031, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 484, 65031, 65097, 65103] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 484, 65031, 65097, 65389] 0 (.node [56, 146, 292, 448, 484, 65031, 65097, 65175] 0 .leaf .leaf) (.node [56, 146, 292, 448, 484, 65031, 65097, 65479] 0 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65047, 65097] 0 (.node [56, 146, 292, 448, 65025, 65103] 0 (.node [56, 146, 292, 448, 504, 65031, 65097, 65145] 0 (.node [56, 146, 292, 448, 484, 65031, 65097, 65517] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65039, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65087, 65097, 65175] 0 (.node [56, 146, 292, 448, 65031, 65081, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65095, 65097] 0 .leaf .leaf)))) (.node [56, 146, 292, 448, 65031, 65097, 65129] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65391] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65175] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65145] 0 (.node [56, 146, 292, 448, 65031, 65097, 65101] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65389] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65487] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65479] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65113] 0 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65145, 65319] 0 (.node [56, 146, 292, 448, 65031, 65097, 65145, 65243] 0 (.node [56, 146, 292, 448, 65031, 65097, 65145, 65175] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65145, 65275] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65159] 0 (.node [56, 146, 292, 448, 65031, 65097, 65145, 65529] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65171] 0 .leaf .leaf))))) (.node [56, 146, 292, 480, 65031, 65097] 0 (.node [56, 146, 292, 448, 65039, 65097] 0 (.node [56, 146, 292, 448, 65031, 65103, 65145] 0 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65481] 0 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65481] 0 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65463] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65099] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65129] 0 (.node [56, 146, 292, 448, 65031, 65103, 65481] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65145, 65481] 0 .leaf .leaf))) (.node [56, 146, 292, 448, 65097, 65175, 65319] 0 (.node [56, 146, 292, 448, 65097, 65103, 65319] 0 (.node [56, 146, 292, 448, 65097, 65103, 65175] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65097, 65159] 0 .leaf .leaf)) (.node [56, 146, 292, 466, 484, 65031, 65097] 0 (.node [56, 146, 292, 450, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 466, 65031, 65097, 65481] 0 .leaf .leaf)))) (.node [56, 292, 402, 448, 65031, 65097] 0 (.node [56, 146, 420, 448, 65031, 65097] 0 (.node [56, 146, 316, 448, 484, 65031, 65097] 0 (.node [56, 146, 300, 448, 65031, 65097] 0 (.node [56, 146, 292, 484, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 316, 448, 65031, 65097, 65319] 0 .leaf .leaf)) (.node [56, 186, 292, 448, 466, 65031, 65097] 0 (.node [56, 146, 448, 484, 65031, 65097, 65319] 0 .leaf .leaf) (.node [56, 186, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf))) (.node [146, 186, 292, 448, 65031, 65097, 65145] 0 (.node [56, 292, 448, 65031, 65097, 65171] 0 (.node [56, 292, 448, 466, 65031, 65097, 65175] 0 .leaf .leaf) (.node [146, 186, 292, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [146, 292, 316, 448, 65031, 65097, 65145] 0 (.node [146, 292, 312, 448, 65031, 65097] 0 .leaf .leaf) (.node [146, 292, 448, 65031, 65081, 65097] 0 .leaf .leaf)))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit8 : bank8.inspect (pricedAudit minorT minorPairs 7 bank7 hint7)=true := by decide +kernel
theorem safe8 : knownSafe minorT 8 bank8 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 7 _ _ _ safe7 audit8
def hint9 (_ : List W) := 0
def bank9 : Cache := (.node [56, 146, 292, 448, 484, 65031, 65097] 0 (.node [56, 128, 146, 292, 448, 65031, 65097] 0 (.node [16, 56, 146, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 65031, 65097] 0 (.node [2, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [8, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)) (.node [56, 64, 146, 292, 448, 65031, 65097] 0 (.node [32, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 316, 448, 65031, 65097] 0 (.node [56, 146, 256, 292, 448, 65031, 65097] 0 (.node [56, 146, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 466, 65031, 65097] 0 (.node [56, 146, 292, 438, 448, 65031, 65097] 0 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65175] 0 (.node [56, 146, 292, 448, 65031, 65087, 65097] 0 (.node [56, 146, 292, 448, 65025, 65031, 65097] 0 (.node [56, 146, 292, 448, 504, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65145] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65389] 0 (.node [56, 146, 292, 448, 65031, 65097, 65319] 0 (.node [56, 146, 292, 448, 65031, 65097, 65243] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65481] 0 (.node [56, 146, 292, 448, 65031, 65097, 65479] 0 .leaf .leaf) .leaf))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit9 : bank9.inspect (pricedAudit minorT minorPairs 8 bank8 hint8)=true := by decide +kernel
theorem safe9 : knownSafe minorT 9 bank9 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 8 _ _ _ safe8 audit9
def hint10 (_ : List W) := 0
def bank10 : Cache := (.node [56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit10 : bank10.inspect (pricedAudit minorT minorPairs 9 bank9 hint9)=true := by decide +kernel
theorem safe10 : knownSafe minorT 10 bank10 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 9 _ _ _ safe9 audit10
theorem lower : ¬ build basicOps minorT.toFinset 10 minorRaw.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := minorRaw.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : minorRaw.Nodup).filter _
  have hr : live basicOps minorT.toFinset 10 ws.toFinset := he.symm ▸ hrun
  have go := candidate_live minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 10 bank10 safe10 hnd hr
  have yes : minorRaw.sublists.any (candidate minorT minorPairs 10 bank10)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  have no : minorRaw.sublists.any (candidate minorT minorPairs 10 bank10)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end Minor0

namespace Wide
abbrev allBits : W := BitVec.allOnes 16
def constant (w : W) : Prop := w = 0 ∨ w = allBits
instance (w : W) : Decidable (constant w) := inferInstanceAs (Decidable (_ ∨ _))
def weight (φ : W → W) (x : W) : ℕ := if constant (φ x) then 1 else 0
def mass (φ : W → W) (s : Finset W) := ∑ x ∈ s, weight φ x
def stock (φ : W → W) (s : Finset W) := insert 0 (insert allBits (s.image φ))

theorem build_lift {T S U : Finset W} {d : ℕ} (h : build basicOps T d U) (hu : U ⊆ S) :
    build basicOps T d S := by
  induction d generalizing S U with
  | zero => exact Finset.Subset.trans h hu
  | succ d ih =>
    rcases h with skip | ⟨a,ha,b,hb,hn,z,hz,tail⟩
    · exact Or.inl (ih skip hu)
    · exact Or.inr ⟨a,hu ha,b,hu hb,hn,z,hz,ih tail (Finset.insert_subset_insert _ hu)⟩

theorem weight_le (φ : W → W) (x : W) : weight φ x ≤ 1 := by
  unfold weight; split <;> omega

theorem mass_insert_le (φ : W → W) (r : Finset W) (a : W) :
    mass φ (insert a r) ≤ weight φ a + mass φ r := by
  by_cases h : a ∈ r
  · simp [Finset.insert_eq_of_mem h]
  · simp [mass,Finset.sum_insert h]

theorem stock_closed (φ : W → W) {a b z : W} (hz : φ z ∈ basicOps (φ a) (φ b))
    (ha : constant (φ a) ∨ constant (φ b)) :
    constant (φ z) ∨ φ z = φ a ∨ φ z = φ b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  have la (x : W) : allBits &&& x = x := BitVec.allOnes_and
  have ra (x : W) : x &&& allBits = x := BitVec.and_allOnes
  have lo (x : W) : allBits ||| x = allBits := BitVec.allOnes_or
  have ro (x : W) : x ||| allBits = allBits := BitVec.or_allOnes
  rcases hz with h|h <;> rw [h] <;>
    rcases ha with (ca|ca)|(cb|cb) <;> first | rw [ca] | rw [cb]
  all_goals (try simp only [la,ra,lo,ro]) <;> simp [constant]

theorem contract_aux (φ : W → W) (hom : ∀ a b z, z ∈ basicOps a b → φ z ∈ basicOps (φ a) (φ b))
    {T : Finset W} (nc : ∀ t ∈ T, ¬constant (φ t)) {n : ℕ} {s : Finset W}
    (h : live basicOps T n s) :
    ∃ q, build basicOps (T.image φ) q (stock φ s) ∧ q + mass φ s ≤ n := by
  induction n generalizing s with
  | zero =>
    change s = T at h
    subst s
    have zero : mass φ T = 0 := Finset.sum_eq_zero fun i hi => by simp [weight,nc i hi]
    exact ⟨0,fun _ hu => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),by simp [zero]⟩
  | succ n ih =>
    rcases h with skip|⟨a,ha,b,hb,hn,z,hz,hout,r,eq,tail⟩
    · obtain ⟨q,hb,le⟩ := ih skip
      exact ⟨q,hb,by omega⟩
    · subst s
      have nz : z ∉ r := fun hr => hout (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))
      have hz' := hom a b z hz
      obtain ⟨q,hb,le⟩ := ih tail
      have m1 := mass_insert_le φ (insert b r) a
      have m2 := mass_insert_le φ r b
      have mz : mass φ (insert z r) = weight φ z + mass φ r := by simp [mass,nz]
      rw [mz] at le
      let S := stock φ (insert a (insert b r))
      have ha' : φ a ∈ S := by simp [S,stock]
      have hb' : φ b ∈ S := by simp [S,stock]
      have lift (V : Finset W) (hV : S ⊆ V) (hZ : φ z ∈ V) : stock φ (insert z r) ⊆ V := by
        intro x hx
        simp only [stock,Finset.image_insert,Finset.mem_insert] at hx
        rcases hx with rfl|rfl|rfl|hm
        · exact hV (by simp [S,stock])
        · exact hV (by simp [S,stock])
        · exact hZ
        · exact hV (by simp [S,stock,hm])
      by_cases c : constant (φ a) ∨ constant (φ b)
      · have got : φ z ∈ S := by
          rcases stock_closed φ hz' c with (eq|eq)|eq|eq
          · simp [S,stock,eq]
          · simp [S,stock,eq]
          · exact eq ▸ ha'
          · exact eq ▸ hb'
        refine ⟨q,build_lift hb (lift S (fun _ h => h) got),?_⟩
        by_cases ca : constant (φ a) <;> by_cases cb : constant (φ b)
        · have cz : constant (φ z) := by
            rcases stock_closed φ hz' c with h|h|h
            · exact h
            · exact h ▸ ca
            · exact h ▸ cb
          simp only [weight,if_pos ca,if_pos cb,if_pos cz] at m1 m2 le
          omega
        · simp only [weight,if_pos ca,if_neg cb] at m1 m2; omega
        · simp only [weight,if_neg ca,if_pos cb] at m1 m2; omega
        · exact False.elim (c.elim ca cb)
      · have ca : ¬constant (φ a) := fun t => c (.inl t)
        have cb : ¬constant (φ b) := fun t => c (.inr t)
        simp only [weight,if_neg ca,if_neg cb] at m1 m2
        by_cases same : φ a = φ b
        · have eq : φ z = φ a := by
            rw [← same] at hz'
            simpa [basicOps,ops] using hz'
          exact ⟨q,build_lift hb (lift S (fun _ h => h) (eq ▸ ha')),by omega⟩
        · exact ⟨q+1,Or.inr ⟨_,ha',_,hb',same,_,hz',build_lift hb (lift (insert (φ z) S)
             (fun _ h => Finset.mem_insert_of_mem h) (Finset.mem_insert_self _ _))⟩,by omega⟩


def coord (i : Fin 16) (m code : Nat) :=
  (code >>> (4*(if i.val<m then i.val else 0))) % 16
def rectangle (m code : Nat) (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 16 => w.getLsbD (coord i m code))).cast List.length_ofFn
theorem rectangle_bit (m code : Nat) (w : W) (i : Fin 16) :
    (rectangle m code w).getLsbD i.val = w.getLsbD (coord i m code) := by
  simp only [rectangle,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
theorem rectangle_hom (m code : Nat) (a b z : W) (hz : z∈basicOps a b) :
    rectangle m code z ∈ basicOps (rectangle m code a) (rectangle m code b) := by
  simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
  rcases hz with rfl|rfl
  · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [rectangle_bit m code _ ⟨i,hi⟩,BitVec.getLsbD_and,BitVec.getLsbD_and,
      rectangle_bit m code a ⟨i,hi⟩,rectangle_bit m code b ⟨i,hi⟩]
  · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [rectangle_bit m code _ ⟨i,hi⟩,BitVec.getLsbD_or,BitVec.getLsbD_or,
      rectangle_bit m code a ⟨i,hi⟩,rectangle_bit m code b ⟨i,hi⟩]

def rawPlus (R : List W) := 0 :: (BitVec.allOnes 16) :: R
def onceBank (R : List W) := R ++ (R.flatMap fun a => R.flatMap fun b => ops a b)
def expense (R V : List W) := V.countP fun v => !(R.contains v)
theorem makeBank (T : Finset W) (R V : List W)
    (hv : ∀ w∈V, w∈onceBank R) {U : Finset W} (hr : R.toFinset ⊆ U) (q : Nat)
    (tail : build basicOps T q (V.toFinset ∪ U)) :
    build basicOps T (q + expense R V) U := by
  induction V generalizing U with
  | nil => simpa [expense] using tail
  | cons z zs ih =>
    have cut : build basicOps T q (zs.toFinset ∪ insert z U) := by
      have eq : zs.toFinset ∪ insert z U = (z::zs).toFinset ∪ U := by
        ext w
        simp only [Finset.mem_union,Finset.mem_insert,List.toFinset_cons]
        tauto
      rw [eq]; exact tail
    have after := ih (fun w hw => hv w (List.mem_cons_of_mem _ hw))
      (U:=insert z U) (fun u hu => Finset.mem_insert_of_mem (hr hu)) cut
    by_cases h : z ∈ R
    · have zz := hr (List.mem_toFinset.mpr h)
      rw [Finset.insert_eq_of_mem zz] at after
      simpa [expense,List.countP_cons,h] using after
    · have got := hv z (by simp)
      simp only [onceBank,List.mem_append,List.mem_flatMap] at got
      rcases got with e|⟨a,ha,b,hb,hop⟩
      · exact False.elim (h e)
      · have ne : a ≠ b := by
          intro same; subst b
          have eq : z=a := by simpa [ops] using hop
          exact h (eq ▸ ha)
        have use : build basicOps T ((q+expense R zs)+1) U :=
          Or.inr ⟨a,hr (List.mem_toFinset.mpr ha),b,hr (List.mem_toFinset.mpr hb),ne,z,List.mem_toFinset.mpr hop,after⟩
        simpa [expense,List.countP_cons,h,Nat.add_assoc] using use

theorem baseWithoutConstants (T R : List W) (k : Nat) (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16)
    (h : build basicOps T.toFinset k (rawPlus R).toFinset) :
    build basicOps T.toFinset k R.toFinset := by
  obtain ⟨S,sub,hr⟩ := compress h
  have small : S ⊆ R.toFinset := by
    intro w hw
    have nn := blockedConst nc hr w hw
    have hm := List.mem_toFinset.mp (sub hw)
    simp only [rawPlus,List.mem_cons] at hm
    exact List.mem_toFinset.mpr ((hm.resolve_left nn.1).resolve_left nn.2)
  have bridge {d : Nat} {Z : Finset W} (run : live basicOps T.toFinset d Z) :
      build basicOps T.toFinset d Z := by
    induction d generalizing Z with
    | zero => change Z=T.toFinset at run; exact run ▸ Finset.Subset.rfl
    | succ d ih =>
      rcases run with skip|⟨a,ha,b,hb,ne,z,hz,hnc,rest,eq,tail⟩
      · exact Or.inl (ih skip)
      · refine Or.inr ⟨a,ha,b,hb,ne,z,hz,build_lift (ih tail) ?_⟩
        apply Finset.insert_subset_insert
        intro x hx; rw [eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  exact build_lift (bridge hr) small

theorem extend_budget_build {T B : Finset W} {d k : Nat} (h : build basicOps T d B) (le : d≤k) : build basicOps T k B := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

def chartCheck (T A R : List W) (k p m code : Nat) (ws : List W) :=
  let V := ws.map (rectangle m code)
  let U := rawPlus R
  decide (V.length ≤ 16) && decide ((T.map (rectangle m code)).toFinset=A.toFinset) &&
    decide (k + expense U V < p + mass (rectangle m code) ws.toFinset) &&
      V.all fun v => (onceBank U).contains v

theorem chartCheck_sound (T A R : List W) (k p m code : Nat) (ws : List W)
    (hbase : ¬ build basicOps A.toFinset (p-1) R.toFinset)
    (nn : ∀ w∈A.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (h : chartCheck T A R k p m code ws=true) :
    ¬live basicOps T.toFinset k ws.toFinset := by
  intro held
  simp only [chartCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  let φ := rectangle m code
  have im : T.toFinset.image φ=A.toFinset := by
    rw [←h.1.1.2]; ext w; simp [φ]
  have nc : ∀ w∈T.toFinset, ¬constant (φ w) := by
    intro w hw cw
    have n := nn _ (im ▸ Finset.mem_image_of_mem φ hw)
    exact cw.elim n.1 n.2
  obtain ⟨q,hb,le⟩ := contract_aux φ (rectangle_hom m code) nc held
  rw [im] at hb
  let V := ws.map φ
  let R' := rawPlus R
  have sub : stock φ ws.toFinset ⊆ V.toFinset ∪ R'.toFinset := by
    intro w hw; simp only [stock,Finset.mem_insert] at hw
    rcases hw with rfl|rfl|hm
    · simp [R',rawPlus]
    · simp [R',rawPlus,allBits]
    · exact Finset.mem_union_left _ (by simpa [V] using hm)
  have gen := makeBank A.toFinset R' V (fun w hw => List.contains_iff_mem.mp (List.all_eq_true.mp h.2 w hw))
    (U:=R'.toFinset) (fun _ hh => hh) q (build_lift hb sub)
  have rel : q+expense R' V ≤ p-1 := by
    have hh := h.1.2
    change k + expense R' V < p + mass φ ws.toFinset at hh
    omega
  apply hbase
  apply baseWithoutConstants A R (p-1) nn
  exact extend_budget_build gen rel


end Wide

set_option maxRecDepth 2000 in
set_option maxHeartbeats 0 in
theorem under10 : inputs.sublists.all (fun ws => !(cover flags ws) ||
  Wide.chartCheck targets Minor0.minorT Minor0.minorRaw 12 11 9 50087744289 ws)=true := by decide +kernel
theorem no_twelve (C : Circuit) (j : Nat) (hm : Monotone2 C) (hs : C.size ≤ 12)
    (hf : PEqualNP.Represents.Represents A C)
    (hc : PEqualNP.Represents.Represents (fun u v => !(A u v)) {C with output:=j}) : False := by
  obtain ⟨S,sub,liveC⟩ := joint_live C j hm hf hc
  let ws := inputs.filter (fun w => decide (w∈S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have alive : live basicOps targets.toFinset 12 ws.toFinset := by
    rw [he]; simpa [targets,goals] using lift_live_budget liveC hs
  have sep := cover_live valid_flags alive
  have checked := List.all_eq_true.mp under10 ws (List.mem_sublists.mpr List.filter_sublist)
  have branch : Wide.chartCheck targets Minor0.minorT Minor0.minorRaw 12 11 9 50087744289 ws=true := by
    simpa [sep] using checked
  exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor0.lower (nonconstantList _ (by decide +kernel)) branch alive
end PEqualNP.Outside.L_clb_163
