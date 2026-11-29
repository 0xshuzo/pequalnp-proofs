import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_162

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


def goals : Finset W := {855, 64680}
def inputs : List W := [15,240,3840,61440,4369,8738,17476,34952]
def samp (k : Fin 16) : Fin 4 × Fin 4 := (⟨k.val / 4, by omega⟩,⟨k.val % 4, by omega⟩)
def A (u v : Fin 4) := (855 : ℕ).testBit (4 * u.val + v.val)
theorem input_rows : ∀ k : Fin 16,
  inputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by decide +kernel
theorem goal_rows : ∀ k : Fin 16, bit k 855 = A (samp k).1 (samp k).2 ∧
    bit k 64680 = !(A (samp k).1 (samp k).2) := by decide +kernel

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
  apply compile C.gates (fun t => if t = 855 then C.output else j) hg inputs _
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

def targets : List W := [855,64680]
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
def minorT := ([65053, 482] : List W)
def minorRaw := ([65031, 56, 448, 65097, 146, 292] : List W)
def minorPairs := pairList minorT 9
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def bank1 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (audit minorT minorPairs 0 bank0)=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ safe0 audit1
def bank2 : Cache := (.node [316, 482, 65097, 65175] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (audit minorT minorPairs 1 bank1)=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ safe1 audit2
def bank3 : Cache := (.node [34, 316, 448, 65097, 65175] 0 (.node [20, 186, 448, 65097, 65319] 90417 (.node [2, 316, 480, 65097, 65175] 0 .leaf .leaf) (.node [32, 316, 450, 65097, 65175] 0 .leaf .leaf)) (.node [146, 316, 482, 65031, 65097] 0 (.node [56, 292, 482, 65097, 65175] 0 .leaf .leaf) .leaf))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (audit minorT minorPairs 2 bank2)=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ safe2 audit3
def bank4 : Cache := (.node [56, 146, 480, 65031, 65097, 65405] 86339 (.node [32, 146, 316, 480, 65031, 65097] 86339 (.node [8, 56, 292, 450, 65097, 65175] 86339 (.node [2, 186, 292, 448, 65031, 65113] 86323 (.node [2, 56, 292, 450, 65097, 65175] 86339 (.node [2, 56, 292, 448, 65031, 65113] 86323 (.node [2, 56, 146, 448, 65101, 65319] 86337 (.node [2, 32, 316, 448, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [2, 56, 292, 450, 65031, 65113] 91443 (.node [2, 56, 292, 448, 65031, 65497] 86323 .leaf .leaf) .leaf)) (.node [2, 58, 292, 448, 65031, 65113] 86323 (.node [2, 56, 448, 484, 65031, 65113] 86323 (.node [2, 56, 292, 480, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [2, 146, 316, 480, 65031, 65097] 0 .leaf .leaf))) (.node [4, 56, 292, 450, 65097, 65175] 86339 (.node [4, 56, 146, 450, 65097, 65319] 86337 (.node [4, 56, 146, 448, 65113, 65319] 90433 (.node [4, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 480, 65031, 65101] 86337 (.node [4, 56, 146, 480, 65031, 65097] 86337 .leaf .leaf) .leaf)) (.node [4, 186, 292, 448, 65031, 65113] 90417 (.node [4, 146, 316, 480, 65031, 65097] 86337 (.node [4, 60, 146, 480, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [8, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf)))) (.node [20, 56, 146, 448, 65097, 65319] 91441 (.node [16, 56, 292, 450, 65097, 65175] 86323 (.node [16, 56, 292, 450, 65031, 65097] 86323 (.node [16, 56, 146, 448, 65101, 65319] 91441 (.node [8, 146, 316, 480, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [16, 56, 292, 450, 65047, 65097] 86323 (.node [16, 56, 292, 450, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [16, 186, 292, 448, 65031, 65113] 86323 (.node [16, 186, 292, 448, 65031, 65101] 90417 (.node [16, 146, 316, 480, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [16, 186, 292, 480, 65031, 65097] 86323 .leaf .leaf))) (.node [32, 56, 146, 448, 65101, 65319] 86337 (.node [32, 56, 146, 448, 65031, 65101] 86337 (.node [24, 186, 292, 448, 65031, 65113] 86323 (.node [20, 186, 292, 448, 65031, 65097] 90417 .leaf .leaf) .leaf) (.node [32, 56, 146, 448, 65063, 65101] 86337 (.node [32, 56, 146, 448, 65031, 65485] 86337 .leaf .leaf) .leaf)) (.node [32, 56, 448, 466, 65031, 65101] 86337 (.node [32, 56, 292, 450, 65097, 65175] 0 (.node [32, 56, 146, 480, 65031, 65101] 90433 .leaf .leaf) .leaf) (.node [32, 146, 316, 450, 65031, 65097] 0 .leaf .leaf))))) (.node [56, 146, 448, 504, 65101, 65319] 86337 (.node [56, 146, 256, 448, 65101, 65319] 86337 (.node [56, 64, 146, 448, 65101, 65319] 86337 (.node [34, 146, 316, 448, 65031, 65097] 0 (.node [34, 56, 292, 448, 65097, 65175] 0 (.node [32, 186, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [56, 60, 146, 480, 65031, 65097] 86339 (.node [56, 58, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [56, 130, 292, 450, 65097, 65175] 86339 (.node [56, 128, 146, 448, 65101, 65319] 86337 (.node [56, 64, 292, 450, 65097, 65175] 86323 .leaf .leaf) .leaf) (.node [56, 146, 186, 448, 65101, 65319] 91441 .leaf .leaf))) (.node [56, 146, 316, 448, 65101, 65319] 86337 (.node [56, 146, 292, 480, 65031, 65113] 90433 (.node [56, 146, 292, 450, 65031, 65101] 91443 (.node [56, 146, 292, 448, 65031, 65117] 90433 .leaf .leaf) .leaf) (.node [56, 146, 308, 480, 65031, 65097] 86339 (.node [56, 146, 292, 482, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 448, 480, 65031, 65101] 86337 (.node [56, 146, 448, 466, 65101, 65319] 86337 (.node [56, 146, 438, 448, 65101, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65101, 65319] 86337 .leaf .leaf)))) (.node [56, 146, 448, 65101, 65319, 65343] 86337 (.node [56, 146, 448, 65087, 65101, 65319] 86337 (.node [56, 146, 448, 65031, 65101, 65511] 86337 (.node [56, 146, 448, 65031, 65063, 65101] 86337 (.node [56, 146, 448, 65029, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65063, 65101] 86337 (.node [56, 146, 448, 65031, 65319, 65485] 86337 .leaf .leaf) .leaf)) (.node [56, 146, 448, 65101, 65175, 65319] 86337 (.node [56, 146, 448, 65101, 65149, 65319] 86337 (.node [56, 146, 448, 65101, 65103, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65247, 65319] 86337 .leaf .leaf))) (.node [56, 146, 448, 65101, 65319, 65485] 86337 (.node [56, 146, 448, 65101, 65319, 65463] 86337 (.node [56, 146, 448, 65101, 65319, 65391] 86337 (.node [56, 146, 448, 65101, 65319, 65389] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65319, 65479] 86337 .leaf .leaf)) (.node [56, 146, 480, 508, 65031, 65097] 86339 (.node [56, 146, 480, 484, 65031, 65097] 86339 (.node [56, 146, 448, 65101, 65319, 65511] 86337 .leaf .leaf) .leaf) (.node [56, 146, 480, 65031, 65097, 65101] 86339 .leaf .leaf)))))) (.node [146, 186, 316, 480, 65031, 65097] 86339 (.node [56, 292, 450, 65047, 65097] 86339 (.node [56, 292, 448, 506, 65031, 65113] 86323 (.node [56, 256, 292, 450, 65097, 65175] 86323 (.node [56, 186, 292, 448, 65031, 65497] 86323 (.node [56, 150, 292, 450, 65031, 65097] 86339 (.node [56, 146, 480, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 186, 448, 484, 65031, 65113] 86323 (.node [56, 186, 292, 450, 65097, 65175] 86339 .leaf .leaf) .leaf)) (.node [56, 292, 448, 450, 65031, 65113] 86323 (.node [56, 292, 438, 450, 65097, 65175] 86339 (.node [56, 292, 316, 450, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 292, 448, 466, 65101, 65319] 86337 .leaf .leaf))) (.node [56, 292, 450, 65031, 65047, 65097] 86339 (.node [56, 292, 450, 486, 65097, 65175] 86339 (.node [56, 292, 450, 466, 65097, 65175] 86339 (.node [56, 292, 450, 466, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65025, 65097, 65175] 86323 (.node [56, 292, 450, 506, 65097, 65175] 86339 .leaf .leaf) .leaf)) (.node [56, 292, 450, 65031, 65097, 65495] 86339 (.node [56, 292, 450, 65031, 65097, 65247] 86339 (.node [56, 292, 450, 65031, 65097, 65113] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65031, 65113] 0 .leaf .leaf)))) (.node [56, 292, 450, 65097, 65175, 65483] 86339 (.node [56, 292, 450, 65097, 65175, 65247] 86339 (.node [56, 292, 450, 65097, 65145, 65175] 86339 (.node [56, 292, 450, 65097, 65103, 65175] 86339 (.node [56, 292, 450, 65087, 65097, 65175] 86323 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175, 65243] 86339 (.node [56, 292, 450, 65097, 65175, 65215] 86323 .leaf .leaf) .leaf)) (.node [56, 292, 450, 65097, 65175, 65463] 86339 (.node [56, 292, 450, 65097, 65175, 65389] 86339 (.node [56, 292, 450, 65097, 65175, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175, 65479] 86339 .leaf .leaf))) (.node [60, 146, 480, 65031, 65097] 86339 (.node [56, 448, 466, 65101, 65319] 86337 (.node [56, 448, 466, 65031, 65101, 65319] 86337 (.node [56, 292, 450, 65097, 65175, 65495] 86339 .leaf .leaf) .leaf) (.node [58, 292, 448, 65031, 65113] 86323 .leaf .leaf)) (.node [128, 146, 316, 480, 65031, 65097] 86337 (.node [64, 186, 292, 448, 65031, 65113] 86323 (.node [64, 146, 316, 480, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [128, 186, 292, 448, 65031, 65113] 86323 .leaf .leaf))))) (.node [186, 292, 316, 448, 65031, 65113] 86323 (.node [146, 316, 480, 65031, 65097, 65103] 86339 (.node [146, 316, 480, 498, 65031, 65097] 86339 (.node [146, 316, 438, 480, 65031, 65097] 86339 (.node [146, 288, 316, 480, 65031, 65097] 86339 (.node [146, 186, 448, 484, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [146, 316, 480, 484, 65031, 65097] 86339 (.node [146, 316, 446, 480, 65031, 65097] 86339 .leaf .leaf) .leaf)) (.node [146, 316, 480, 65025, 65031, 65097] 86339 (.node [146, 316, 480, 508, 65031, 65097] 86339 (.node [146, 316, 480, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65087, 65097] 86337 .leaf .leaf))) (.node [146, 316, 480, 65031, 65097, 65389] 86339 (.node [146, 316, 480, 65031, 65097, 65243] 86339 (.node [146, 316, 480, 65031, 65097, 65175] 0 (.node [146, 316, 480, 65031, 65097, 65145] 86339 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65097, 65343] 86337 (.node [146, 316, 480, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf)) (.node [146, 316, 480, 65031, 65097, 65513] 86339 (.node [146, 316, 480, 65031, 65097, 65511] 86339 (.node [146, 316, 480, 65031, 65097, 65405] 86339 .leaf .leaf) .leaf) (.node [186, 256, 292, 448, 65031, 65113] 86323 .leaf .leaf)))) (.node [186, 292, 448, 65031, 65113, 65175] 86323 (.node [186, 292, 448, 506, 65031, 65113] 86323 (.node [186, 292, 448, 466, 65031, 65113] 86323 (.node [186, 292, 446, 448, 65031, 65113] 86323 (.node [186, 292, 438, 448, 65031, 65113] 86339 .leaf .leaf) .leaf) (.node [186, 292, 448, 504, 65031, 65113] 86323 (.node [186, 292, 448, 484, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [186, 292, 448, 65031, 65113, 65119] 86323 (.node [186, 292, 448, 65031, 65087, 65113] 86323 (.node [186, 292, 448, 65025, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65113, 65145] 86323 .leaf .leaf))) (.node [186, 292, 448, 65031, 65113, 65405] 86323 (.node [186, 292, 448, 65031, 65113, 65275] 86323 (.node [186, 292, 448, 65031, 65113, 65243] 86323 (.node [186, 292, 448, 65031, 65113, 65215] 86323 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65113, 65319] 90417 .leaf .leaf)) (.node [186, 316, 448, 65097, 65175, 65319] 0 (.node [186, 292, 448, 65031, 65113, 65497] 86323 (.node [186, 292, 448, 65031, 65113, 65479] 86323 .leaf .leaf) .leaf) (.node [186, 448, 484, 65031, 65113] 86323 .leaf .leaf)))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (audit minorT minorPairs 3 bank3)=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ safe3 audit4
def bank5 : Cache := (.node [32, 146, 316, 448, 466, 65031, 65097] 86339 (.node [4, 56, 146, 448, 65097, 65103, 65319] 86337 (.node [2, 56, 292, 448, 65097, 65175, 65389] 86339 (.node [2, 56, 256, 292, 448, 65097, 65175] 86323 (.node [2, 32, 56, 292, 448, 65097, 65175] 0 (.node [2, 16, 56, 292, 448, 65047, 65097] 86323 (.node [2, 16, 56, 292, 448, 65031, 65097] 86323 (.node [2, 4, 56, 292, 448, 65097, 65175] 86339 (.node [2, 4, 56, 146, 448, 65097, 65319] 86337 .leaf .leaf) (.node [2, 8, 56, 292, 448, 65097, 65175] 86339 .leaf .leaf)) (.node [2, 16, 56, 292, 448, 65031, 65481] 86323 (.node [2, 16, 56, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [2, 16, 58, 292, 448, 65031, 65097] 86323 (.node [2, 16, 56, 292, 450, 65031, 65097] 91443 (.node [2, 16, 56, 292, 448, 65097, 65175] 86323 .leaf .leaf) (.node [2, 16, 56, 448, 484, 65031, 65097] 86323 .leaf .leaf)) (.node [2, 18, 56, 292, 448, 65031, 65097] 86339 (.node [2, 16, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf))) (.node [2, 56, 146, 292, 448, 65097, 65175] 86339 (.node [2, 56, 128, 292, 448, 65097, 65175] 86323 (.node [2, 56, 58, 292, 448, 65097, 65175] 86339 (.node [2, 32, 146, 316, 448, 65031, 65097] 0 .leaf .leaf) (.node [2, 56, 64, 292, 448, 65097, 65175] 86323 .leaf .leaf)) (.node [2, 56, 146, 292, 448, 65031, 65113] 91443 (.node [2, 56, 146, 292, 448, 65031, 65101] 91443 .leaf .leaf) .leaf)) (.node [2, 56, 146, 292, 480, 65031, 65097] 0 (.node [2, 56, 146, 292, 450, 65097, 65175] 91443 (.node [2, 56, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [2, 56, 186, 292, 448, 65097, 65175] 86339 (.node [2, 56, 150, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf)))) (.node [2, 56, 292, 448, 65031, 65097, 65495] 86339 (.node [2, 56, 292, 448, 484, 65097, 65175] 86339 (.node [2, 56, 292, 448, 450, 65097, 65175] 86339 (.node [2, 56, 292, 316, 448, 65097, 65175] 0 (.node [2, 56, 292, 294, 448, 65097, 65175] 86339 .leaf .leaf) (.node [2, 56, 292, 438, 448, 65097, 65175] 86339 .leaf .leaf)) (.node [2, 56, 292, 448, 466, 65097, 65175] 86339 (.node [2, 56, 292, 448, 464, 65031, 65097] 86323 .leaf .leaf) .leaf)) (.node [2, 56, 292, 448, 65031, 65097, 65113] 86339 (.node [2, 56, 292, 448, 65025, 65097, 65175] 86323 (.node [2, 56, 292, 448, 504, 65097, 65175] 86339 .leaf .leaf) (.node [2, 56, 292, 448, 65031, 65047, 65097] 86339 .leaf .leaf)) (.node [2, 56, 292, 448, 65031, 65097, 65247] 86339 (.node [2, 56, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf))) (.node [2, 56, 292, 448, 65097, 65145, 65175] 86339 (.node [2, 56, 292, 448, 65087, 65097, 65175] 86323 (.node [2, 56, 292, 448, 65031, 65175, 65481] 86339 (.node [2, 56, 292, 448, 65031, 65113] 0 .leaf .leaf) (.node [2, 56, 292, 448, 65047, 65097] 86339 .leaf .leaf)) (.node [2, 56, 292, 448, 65097, 65103, 65175] 86339 (.node [2, 56, 292, 448, 65097, 65099, 65175] 86339 .leaf .leaf) .leaf)) (.node [2, 56, 292, 448, 65097, 65175, 65243] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65215] 86323 (.node [2, 56, 292, 448, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [2, 56, 292, 448, 65097, 65175, 65319] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65247] 86339 .leaf .leaf) .leaf))))) (.node [4, 56, 146, 186, 448, 65097, 65319] 91441 (.node [4, 32, 56, 146, 448, 65031, 65101] 86337 (.node [2, 56, 292, 450, 65031, 65097, 65243] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65495] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65479] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65463] 86339 .leaf .leaf) (.node [2, 56, 292, 448, 65097, 65175, 65481] 86339 .leaf .leaf)) (.node [2, 56, 292, 450, 65031, 65097, 65175] 95555 (.node [2, 56, 292, 450, 466, 65031, 65097] 86339 .leaf .leaf) .leaf)) (.node [4, 16, 56, 146, 448, 65097, 65319] 91441 (.node [2, 56, 448, 484, 65031, 65097, 65175] 86339 (.node [2, 56, 292, 450, 65097, 65175] 95555 .leaf .leaf) (.node [4, 8, 56, 146, 448, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 32, 56, 146, 448, 65031, 65097] 86337 (.node [4, 16, 186, 292, 448, 65031, 65097] 90417 .leaf .leaf) .leaf))) (.node [4, 32, 146, 316, 448, 65031, 65097] 86337 (.node [4, 32, 56, 146, 480, 65031, 65097] 90433 (.node [4, 32, 56, 146, 448, 65063, 65097] 86337 (.node [4, 32, 56, 146, 448, 65031, 65481] 86337 .leaf .leaf) (.node [4, 32, 56, 146, 448, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 32, 60, 146, 448, 65031, 65097] 86337 (.node [4, 32, 56, 448, 466, 65031, 65097] 86337 .leaf .leaf) .leaf)) (.node [4, 56, 64, 146, 448, 65097, 65319] 86337 (.node [4, 56, 60, 146, 448, 65097, 65319] 86337 (.node [4, 36, 56, 146, 448, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 150, 448, 65097, 65319] 86337 (.node [4, 56, 128, 146, 448, 65097, 65319] 86337 .leaf .leaf) .leaf)))) (.node [4, 56, 146, 448, 480, 65031, 65097] 86337 (.node [4, 56, 146, 292, 450, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 65031, 65485] 86337 (.node [4, 56, 146, 292, 448, 65031, 65101] 86337 (.node [4, 56, 146, 256, 448, 65097, 65319] 86337 .leaf .leaf) (.node [4, 56, 146, 292, 448, 65031, 65113] 90433 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 65101, 65319] 86337 (.node [4, 56, 146, 292, 448, 65097, 65319] 86337 .leaf .leaf) .leaf)) (.node [4, 56, 146, 438, 448, 65097, 65319] 86339 (.node [4, 56, 146, 294, 448, 65031, 65097] 86339 (.node [4, 56, 146, 292, 480, 65031, 65097] 90433 .leaf .leaf) (.node [4, 56, 146, 316, 448, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 466, 65097, 65319] 86337 (.node [4, 56, 146, 448, 452, 65097, 65319] 86337 .leaf .leaf) .leaf))) (.node [4, 56, 146, 448, 65031, 65097, 65511] 86337 (.node [4, 56, 146, 448, 65025, 65097, 65319] 86337 (.node [4, 56, 146, 448, 484, 65097, 65319] 86337 (.node [4, 56, 146, 448, 484, 65031, 65101] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 504, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65031, 65097, 65319] 86337 (.node [4, 56, 146, 448, 65031, 65063, 65097] 86337 .leaf .leaf) .leaf)) (.node [4, 56, 146, 448, 65063, 65097] 86337 (.node [4, 56, 146, 448, 65031, 65319, 65481] 86337 (.node [4, 56, 146, 448, 65031, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65101, 65319] 86337 (.node [4, 56, 146, 448, 65087, 65097, 65319] 86337 .leaf .leaf) .leaf)))))) (.node [16, 186, 292, 448, 464, 65031, 65097] 86323 (.node [16, 56, 58, 292, 448, 65031, 65097] 86323 (.node [4, 56, 292, 448, 466, 65031, 65101] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65391] 86337 (.node [4, 56, 146, 448, 65097, 65319] 86337 (.node [4, 56, 146, 448, 65097, 65175, 65319] 86337 (.node [4, 56, 146, 448, 65097, 65145, 65319] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65243, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65097, 65319, 65389] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65343] 86337 .leaf .leaf) .leaf)) (.node [4, 56, 146, 448, 65097, 65319, 65511] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65479] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65463] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65319, 65481] 86337 .leaf .leaf)) (.node [4, 56, 146, 480, 65031, 65097] 0 (.node [4, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf))) (.node [8, 56, 146, 292, 448, 65031, 65101] 86337 (.node [6, 56, 146, 292, 448, 65031, 65097] 86339 (.node [4, 56, 448, 466, 65031, 65097, 65319] 86337 (.node [4, 56, 292, 448, 466, 65097, 65319] 86337 .leaf .leaf) (.node [4, 56, 448, 466, 65097, 65319] 86337 .leaf .leaf)) (.node [8, 32, 146, 316, 448, 65031, 65097] 86337 (.node [8, 16, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf)) (.node [16, 18, 56, 292, 448, 65031, 65097] 86323 (.node [8, 56, 146, 292, 480, 65031, 65097] 86339 (.node [8, 56, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [16, 32, 186, 292, 448, 65031, 65097] 86323 (.node [16, 32, 146, 316, 448, 65031, 65097] 86339 .leaf .leaf) .leaf)))) (.node [16, 56, 292, 448, 506, 65031, 65097] 86323 (.node [16, 56, 178, 292, 448, 65031, 65097] 86339 (.node [16, 56, 146, 292, 450, 65031, 65097] 91443 (.node [16, 56, 146, 292, 448, 65031, 65113] 86323 (.node [16, 56, 146, 292, 448, 65031, 65101] 91443 .leaf .leaf) (.node [16, 56, 146, 292, 448, 65031, 65497] 86323 .leaf .leaf)) (.node [16, 56, 146, 448, 484, 65031, 65113] 86323 (.node [16, 56, 146, 292, 480, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [16, 56, 186, 448, 484, 65031, 65097] 86323 (.node [16, 56, 186, 292, 448, 65031, 65113] 86323 (.node [16, 56, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) (.node [16, 56, 186, 292, 448, 65031, 65481] 86323 .leaf .leaf)) (.node [16, 56, 292, 448, 466, 65031, 65113] 86323 (.node [16, 56, 292, 448, 450, 65031, 65097] 86323 .leaf .leaf) .leaf))) (.node [16, 146, 186, 448, 484, 65031, 65097] 86323 (.node [16, 128, 186, 292, 448, 65031, 65097] 86323 (.node [16, 58, 292, 448, 65031, 65097] 86323 (.node [16, 56, 292, 450, 65031, 65097] 0 .leaf .leaf) (.node [16, 64, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [16, 146, 186, 292, 448, 65031, 65113] 86323 (.node [16, 146, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf)) (.node [16, 186, 292, 316, 448, 65031, 65097] 86323 (.node [16, 186, 292, 308, 448, 65031, 65097] 86323 (.node [16, 186, 256, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf) (.node [16, 186, 292, 446, 448, 65031, 65097] 86323 (.node [16, 186, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))))) (.node [32, 56, 146, 292, 448, 65031, 65101] 90433 (.node [16, 186, 292, 448, 65031, 65097, 65243] 86323 (.node [16, 186, 292, 448, 65031, 65087, 65097] 86323 (.node [16, 186, 292, 448, 506, 65031, 65097] 86323 (.node [16, 186, 292, 448, 484, 65031, 65097] 86323 (.node [16, 186, 292, 448, 466, 65031, 65097] 86323 .leaf .leaf) (.node [16, 186, 292, 448, 504, 65031, 65097] 86323 .leaf .leaf)) (.node [16, 186, 292, 448, 65031, 65047, 65097] 86323 (.node [16, 186, 292, 448, 65025, 65031, 65097] 86323 .leaf .leaf) .leaf)) (.node [16, 186, 292, 448, 65031, 65097, 65145] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65103] 86323 (.node [16, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) (.node [16, 186, 292, 448, 65031, 65097, 65113] 86323 .leaf .leaf)) (.node [16, 186, 292, 448, 65031, 65097, 65215] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65175] 86323 .leaf .leaf) .leaf))) (.node [16, 186, 448, 484, 65031, 65097] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65479] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65319] 90417 (.node [16, 186, 292, 448, 65031, 65097, 65275] 86323 .leaf .leaf) (.node [16, 186, 292, 448, 65031, 65097, 65389] 86323 .leaf .leaf)) (.node [16, 186, 292, 448, 65031, 65113] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65481] 86323 .leaf .leaf) .leaf)) (.node [24, 56, 146, 292, 448, 65031, 65113] 86339 (.node [20, 56, 146, 292, 448, 65031, 65097] 0 (.node [18, 56, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [32, 56, 60, 146, 448, 65031, 65097] 86339 (.node [32, 36, 56, 146, 448, 65031, 65097] 86339 .leaf .leaf) .leaf)))) (.node [32, 56, 146, 480, 484, 65031, 65097] 86339 (.node [32, 56, 146, 316, 480, 65031, 65097] 98627 (.node [32, 56, 146, 308, 448, 65031, 65097] 86339 (.node [32, 56, 146, 292, 450, 65031, 65097] 0 (.node [32, 56, 146, 292, 448, 65031, 65113] 90433 .leaf .leaf) (.node [32, 56, 146, 292, 480, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 56, 146, 316, 448, 65031, 65481] 86339 (.node [32, 56, 146, 316, 448, 65031, 65097] 86339 .leaf .leaf) .leaf)) (.node [32, 56, 146, 448, 65031, 65097, 65101] 86339 (.node [32, 56, 146, 448, 508, 65031, 65097] 86339 (.node [32, 56, 146, 448, 452, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [32, 56, 146, 448, 65031, 65101] 0 (.node [32, 56, 146, 448, 65031, 65097, 65405] 86339 .leaf .leaf) .leaf))) (.node [32, 146, 186, 316, 448, 65031, 65097] 86339 (.node [32, 64, 146, 316, 448, 65031, 65097] 86337 (.node [32, 56, 316, 448, 466, 65031, 65097] 86339 (.node [32, 56, 146, 480, 65031, 65097, 65389] 86339 .leaf .leaf) (.node [32, 60, 146, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 146, 178, 316, 448, 65031, 65097] 86339 (.node [32, 128, 146, 316, 448, 65031, 65097] 86337 .leaf .leaf) .leaf)) (.node [32, 146, 292, 316, 480, 65031, 65097] 90433 (.node [32, 146, 292, 316, 448, 65031, 65097] 86339 (.node [32, 146, 256, 316, 448, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [32, 146, 316, 446, 448, 65031, 65097] 86339 (.node [32, 146, 316, 438, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))))))) (.node [56, 146, 292, 448, 65097, 65101, 65319] 86339 (.node [56, 146, 292, 316, 448, 65031, 65113] 86339 (.node [56, 60, 146, 448, 65031, 65097, 65319] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65319] 86339 (.node [32, 146, 316, 448, 65031, 65087, 65097] 86337 (.node [32, 146, 316, 448, 508, 65031, 65097] 86339 (.node [32, 146, 316, 448, 484, 65031, 65097] 86339 (.node [32, 146, 316, 448, 480, 65031, 65097] 86339 .leaf .leaf) (.node [32, 146, 316, 448, 504, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 146, 316, 448, 65031, 65063, 65097] 86339 (.node [32, 146, 316, 448, 65025, 65031, 65097] 86339 .leaf .leaf) .leaf)) (.node [32, 146, 316, 448, 65031, 65097, 65145] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65103] 86339 (.node [32, 146, 316, 448, 65031, 65097] 86339 .leaf .leaf) (.node [32, 146, 316, 448, 65031, 65097, 65129] 86339 .leaf .leaf)) (.node [32, 146, 316, 448, 65031, 65097, 65243] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf))) (.node [34, 56, 146, 292, 448, 65031, 65097] 0 (.node [32, 146, 316, 448, 65031, 65097, 65479] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65389] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65343] 86337 .leaf .leaf) (.node [32, 146, 316, 448, 65031, 65097, 65405] 86339 .leaf .leaf)) (.node [32, 146, 316, 480, 65031, 65097] 98627 (.node [32, 146, 316, 448, 65031, 65097, 65481] 86339 .leaf .leaf) .leaf)) (.node [56, 58, 146, 292, 450, 65031, 65097] 86339 (.node [48, 56, 146, 292, 448, 65031, 65097] 86339 (.node [36, 56, 146, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 60, 146, 292, 448, 65031, 65101] 86339 (.node [56, 58, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf)))) (.node [56, 146, 186, 292, 448, 65031, 65113] 0 (.node [56, 128, 146, 292, 480, 65031, 65097] 86339 (.node [56, 64, 146, 292, 480, 65031, 65097] 86339 (.node [56, 64, 146, 292, 448, 65031, 65113] 86323 (.node [56, 64, 146, 292, 448, 65031, 65101] 86337 .leaf .leaf) (.node [56, 64, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 128, 146, 292, 448, 65031, 65113] 86323 (.node [56, 128, 146, 292, 448, 65031, 65101] 86337 .leaf .leaf) .leaf)) (.node [56, 146, 178, 292, 480, 65031, 65097] 86339 (.node [56, 146, 150, 292, 448, 65031, 65101] 86339 (.node [56, 130, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 150, 292, 448, 65097, 65319] 86339 .leaf .leaf)) (.node [56, 146, 186, 292, 448, 65031, 65101] 0 (.node [56, 146, 186, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 288, 292, 480, 65031, 65097] 86339 (.node [56, 146, 256, 292, 448, 65031, 65101] 86337 (.node [56, 146, 186, 292, 480, 65031, 65097] 86339 (.node [56, 146, 186, 292, 450, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 190, 292, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [56, 146, 256, 292, 450, 65031, 65097] 86339 (.node [56, 146, 256, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [56, 146, 292, 308, 448, 65031, 65113] 86339 (.node [56, 146, 292, 294, 450, 65031, 65097] 86339 (.node [56, 146, 292, 294, 448, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65031, 65101] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))))) (.node [56, 146, 292, 448, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 448, 484, 65031, 65101] 86339 (.node [56, 146, 292, 438, 480, 65031, 65097] 86339 (.node [56, 146, 292, 438, 448, 65031, 65101] 86339 (.node [56, 146, 292, 316, 480, 65031, 65097] 0 (.node [56, 146, 292, 316, 450, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 318, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [56, 146, 292, 438, 450, 65031, 65097] 86339 (.node [56, 146, 292, 438, 448, 65031, 65113] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 464, 65031, 65113] 86323 (.node [56, 146, 292, 448, 450, 65097, 65175] 86339 (.node [56, 146, 292, 446, 448, 65031, 65097] 86323 .leaf .leaf) (.node [56, 146, 292, 448, 452, 65031, 65101] 86337 .leaf .leaf)) (.node [56, 146, 292, 448, 466, 65031, 65113] 86339 (.node [56, 146, 292, 448, 466, 65031, 65101] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65087, 65101] 86337 (.node [56, 146, 292, 448, 65025, 65031, 65113] 86323 (.node [56, 146, 292, 448, 504, 65031, 65101] 86339 (.node [56, 146, 292, 448, 484, 65031, 65113] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 504, 65031, 65113] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65047, 65113] 86339 (.node [56, 146, 292, 448, 65029, 65031, 65101] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65097] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65113] 86323 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65215] 86323 (.node [56, 146, 292, 448, 65031, 65097, 65207] 86337 .leaf .leaf) .leaf)))) (.node [56, 146, 292, 448, 65031, 65113, 65119] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65471] 86323 (.node [56, 146, 292, 448, 65031, 65097, 65343] 86323 (.node [56, 146, 292, 448, 65031, 65097, 65335] 86337 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65463] 86337 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65101, 65149] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65103] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65101, 65389] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65319] 0 (.node [56, 146, 292, 448, 65031, 65101, 65247] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65101, 65485] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65479] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65113, 65497] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65319] 0 (.node [56, 146, 292, 448, 65031, 65113, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65145] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65113, 65243] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65113, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65405] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65047, 65097, 65319] 86339 (.node [56, 146, 292, 448, 65031, 65497] 86339 (.node [56, 146, 292, 448, 65031, 65485] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65097, 65099, 65175] 86339 (.node [56, 146, 292, 448, 65063, 65097, 65175] 86339 .leaf .leaf) .leaf)))))) (.node [56, 146, 448, 65097, 65175, 65319, 65389] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65103] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65175] 0 (.node [56, 146, 292, 450, 486, 65031, 65097] 86339 (.node [56, 146, 292, 448, 65101, 65319] 0 (.node [56, 146, 292, 448, 65097, 65175, 65511] 86339 (.node [56, 146, 292, 448, 65097, 65175, 65391] 86323 .leaf .leaf) (.node [56, 146, 292, 448, 65097, 65247, 65319] 86339 .leaf .leaf)) (.node [56, 146, 292, 450, 466, 65031, 65097] 86339 (.node [56, 146, 292, 448, 65175, 65319, 65481] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 450, 65031, 65097, 65099] 86339 (.node [56, 146, 292, 450, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 450, 506, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 450, 65031, 65087, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 450, 65031, 65097, 65145] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65103] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 480, 484, 65031, 65097] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65243] 86339 .leaf .leaf) (.node [56, 146, 292, 450, 65031, 65097, 65389] 86339 .leaf .leaf)) (.node [56, 146, 292, 450, 65097, 65175] 0 (.node [56, 146, 292, 450, 65031, 65097, 65483] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 480, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 480, 504, 65031, 65097] 86339 (.node [56, 146, 292, 480, 498, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 480, 65031, 65087, 65097] 86339 (.node [56, 146, 292, 480, 65031, 65063, 65097] 86339 .leaf .leaf) .leaf)))) (.node [56, 146, 316, 448, 65031, 65319, 65481] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65511] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65243] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65145] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65129] 86339 .leaf .leaf) (.node [56, 146, 292, 480, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [56, 146, 292, 480, 65031, 65097, 65389] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 316, 448, 480, 65031, 65097] 86339 (.node [56, 146, 294, 316, 448, 65031, 65097] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65513] 86339 .leaf .leaf) (.node [56, 146, 308, 448, 65031, 65097, 65319] 86339 .leaf .leaf)) (.node [56, 146, 316, 448, 65031, 65097, 65511] 86339 (.node [56, 146, 316, 448, 65031, 65063, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 448, 484, 65097, 65175, 65319] 86339 (.node [56, 146, 448, 452, 65031, 65097, 65319] 86337 (.node [56, 146, 316, 448, 65097, 65175, 65319] 0 (.node [56, 146, 316, 448, 65097, 65103, 65319] 86339 .leaf .leaf) (.node [56, 146, 316, 480, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 448, 484, 65031, 65113] 86339 (.node [56, 146, 448, 484, 65031, 65101] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 448, 65031, 65097, 65319, 65405] 86339 (.node [56, 146, 448, 65031, 65097, 65101, 65319] 86339 (.node [56, 146, 448, 508, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 65097, 65101, 65319] 86339 (.node [56, 146, 448, 65031, 65101, 65319] 0 .leaf .leaf) .leaf))))) (.node [56, 316, 448, 466, 65031, 65097, 65319] 86339 (.node [56, 186, 292, 448, 65097, 65175, 65319] 0 (.node [56, 186, 292, 448, 65031, 65047, 65097] 86339 (.node [56, 150, 186, 292, 448, 65031, 65097] 86339 (.node [56, 146, 480, 484, 65031, 65097] 86339 (.node [56, 146, 448, 65101, 65319] 0 .leaf .leaf) (.node [56, 146, 480, 65031, 65097, 65389] 86339 .leaf .leaf)) (.node [56, 186, 292, 448, 464, 65031, 65097] 86323 (.node [56, 178, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf)) (.node [56, 186, 292, 448, 65031, 65113] 0 (.node [56, 186, 292, 448, 65031, 65097, 65247] 86339 (.node [56, 186, 292, 448, 65031, 65097, 65113] 86339 .leaf .leaf) (.node [56, 186, 292, 448, 65031, 65097, 65495] 86339 .leaf .leaf)) (.node [56, 186, 292, 448, 65097, 65103, 65175] 86339 (.node [56, 186, 292, 448, 65031, 65175, 65481] 86339 .leaf .leaf) .leaf))) (.node [56, 292, 448, 466, 65097, 65175, 65319] 86339 (.node [56, 292, 448, 450, 65097, 65175] 86339 (.node [56, 186, 448, 484, 65031, 65097, 65175] 86339 (.node [56, 186, 292, 448, 65097, 65175, 65479] 86339 .leaf .leaf) (.node [56, 292, 448, 450, 65031, 65097, 65175] 86339 .leaf .leaf)) (.node [56, 292, 448, 466, 65031, 65113] 86339 (.node [56, 292, 448, 466, 65031, 65101] 86339 .leaf .leaf) .leaf)) (.node [56, 292, 450, 65031, 65097, 65175] 0 (.node [56, 292, 450, 466, 65031, 65097] 86339 (.node [56, 292, 448, 506, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175] 0 (.node [56, 292, 450, 65031, 65097, 65243] 86339 .leaf .leaf) .leaf)))) (.node [146, 292, 316, 448, 65031, 65097, 65129] 86339 (.node [146, 186, 292, 448, 65031, 65097, 65405] 86339 (.node [146, 186, 292, 308, 448, 65031, 65097] 86339 (.node [60, 146, 186, 292, 448, 65031, 65097] 86339 (.node [58, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf) (.node [146, 178, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [146, 186, 292, 448, 65031, 65097, 65113] 86339 (.node [146, 186, 292, 316, 448, 65031, 65481] 86339 .leaf .leaf) .leaf)) (.node [146, 186, 316, 448, 65031, 65097, 65319] 0 (.node [146, 186, 316, 448, 484, 65031, 65097] 86339 (.node [146, 186, 292, 448, 65031, 65113] 0 .leaf .leaf) .leaf) (.node [146, 292, 316, 448, 506, 65031, 65097] 86339 (.node [146, 292, 316, 448, 480, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [186, 292, 316, 448, 466, 65031, 65097] 86339 (.node [146, 316, 448, 504, 65031, 65097, 65319] 86339 (.node [146, 292, 316, 480, 65031, 65097] 0 (.node [146, 292, 316, 448, 65031, 65097, 65275] 86337 .leaf .leaf) (.node [146, 316, 448, 480, 65031, 65097] 86339 .leaf .leaf)) (.node [146, 316, 480, 65031, 65097] 0 (.node [146, 316, 448, 65031, 65097, 65145, 65319] 86305 .leaf .leaf) .leaf)) (.node [186, 292, 448, 65031, 65097, 65113] 86339 (.node [186, 292, 316, 448, 65031, 65097, 65243] 86339 (.node [186, 292, 316, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65113] 0 (.node [186, 292, 448, 65031, 65097, 65145, 65175] 86339 .leaf .leaf) .leaf))))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit5 : bank5.inspect (audit minorT minorPairs 4 bank4)=true := by decide +kernel
theorem safe5 : knownSafe minorT 5 bank5 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ safe4 audit5
def bank6 : Cache := (.node [32, 146, 316, 448, 65031, 65097] 0 (.node [4, 56, 292, 448, 466, 65031, 65097] 86339 (.node [2, 56, 292, 448, 65031, 65097, 65243] 86339 (.node [2, 56, 146, 292, 448, 65025, 65031, 65097] 86339 (.node [2, 56, 146, 186, 292, 448, 65031, 65097] 86339 (.node [2, 32, 56, 146, 292, 448, 65031, 65097] 0 (.node [2, 16, 56, 146, 292, 448, 65031, 65097] 91443 (.node [2, 8, 56, 146, 292, 448, 65031, 65097] 86339 (.node [2, 4, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [2, 16, 56, 292, 448, 65031, 65097] 0 .leaf .leaf)) (.node [2, 56, 64, 146, 292, 448, 65031, 65097] 86339 (.node [2, 56, 58, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [2, 56, 128, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf))) (.node [2, 56, 146, 292, 448, 450, 65031, 65097] 86339 (.node [2, 56, 146, 292, 316, 448, 65031, 65097] 0 (.node [2, 56, 146, 292, 294, 448, 65031, 65097] 86339 (.node [2, 56, 146, 256, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [2, 56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [2, 56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [2, 56, 146, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) (.node [2, 56, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf)))) (.node [2, 56, 146, 292, 448, 65031, 65097, 65389] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65145] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65099] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097] 86339 (.node [2, 56, 146, 292, 448, 65031, 65087, 65097] 86339 .leaf .leaf) .leaf) (.node [2, 56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf)) (.node [2, 56, 146, 292, 448, 65031, 65097, 65243] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf) (.node [2, 56, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf))) (.node [2, 56, 146, 292, 450, 65031, 65097] 0 (.node [2, 56, 146, 292, 448, 65031, 65481] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65481] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf) (.node [2, 56, 146, 292, 448, 65097, 65175] 0 .leaf .leaf)) (.node [2, 56, 292, 448, 466, 65031, 65097] 86339 (.node [2, 56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf) (.node [2, 56, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf))))) (.node [4, 56, 146, 292, 448, 65025, 65031, 65097] 86339 (.node [4, 56, 146, 150, 292, 448, 65031, 65097] 86339 (.node [4, 32, 56, 146, 448, 65031, 65097] 0 (.node [4, 16, 56, 146, 292, 448, 65031, 65097] 0 (.node [4, 8, 56, 146, 292, 448, 65031, 65097] 86337 (.node [2, 56, 292, 448, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [4, 32, 56, 146, 292, 448, 65031, 65097] 90433 .leaf .leaf)) (.node [4, 56, 64, 146, 292, 448, 65031, 65097] 86337 (.node [4, 56, 60, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 128, 146, 292, 448, 65031, 65097] 86337 .leaf .leaf))) (.node [4, 56, 146, 292, 448, 452, 65031, 65097] 86337 (.node [4, 56, 146, 292, 316, 448, 65031, 65097] 86339 (.node [4, 56, 146, 256, 292, 448, 65031, 65097] 86337 (.node [4, 56, 146, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [4, 56, 146, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf)))) (.node [4, 56, 146, 292, 448, 65031, 65097, 65389] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65145] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65101] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097] 86339 (.node [4, 56, 146, 292, 448, 65031, 65087, 65097] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 65031, 65097, 65243] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) (.node [4, 56, 146, 292, 448, 65031, 65097, 65319] 0 .leaf .leaf))) (.node [4, 56, 146, 292, 448, 65097, 65319] 0 (.node [4, 56, 146, 292, 448, 65031, 65101] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65481] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 448, 65031, 65481] 86339 .leaf .leaf)) (.node [4, 56, 146, 448, 65031, 65097, 65319] 0 (.node [4, 56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65319] 0 .leaf .leaf)))))) (.node [16, 56, 186, 292, 448, 65031, 65097] 0 (.node [16, 56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [16, 56, 64, 146, 292, 448, 65031, 65097] 86323 (.node [8, 56, 146, 292, 448, 65031, 65097] 86339 (.node [8, 56, 146, 186, 292, 448, 65031, 65097] 86339 (.node [8, 32, 56, 146, 292, 448, 65031, 65097] 86339 (.node [8, 16, 56, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [8, 56, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [8, 56, 146, 292, 448, 65031, 65097, 65319] 86339 (.node [8, 56, 146, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) (.node [16, 32, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf))) (.node [16, 56, 146, 292, 316, 448, 65031, 65097] 86339 (.node [16, 56, 146, 256, 292, 448, 65031, 65097] 86323 (.node [16, 56, 146, 186, 292, 448, 65031, 65097] 0 (.node [16, 56, 128, 146, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 308, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [16, 56, 146, 292, 448, 464, 65031, 65097] 86323 (.node [16, 56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf) (.node [16, 56, 146, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf)))) (.node [16, 56, 146, 292, 448, 65031, 65097, 65175] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097] 86339 (.node [16, 56, 146, 292, 448, 65031, 65047, 65097] 86339 (.node [16, 56, 146, 292, 448, 65025, 65031, 65097] 86323 (.node [16, 56, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 448, 65031, 65087, 65097] 86323 .leaf .leaf)) (.node [16, 56, 146, 292, 448, 65031, 65097, 65113] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf) (.node [16, 56, 146, 292, 448, 65031, 65097, 65145] 86339 .leaf .leaf))) (.node [16, 56, 146, 292, 448, 65031, 65097, 65481] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097, 65389] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097, 65319] 0 (.node [16, 56, 146, 292, 448, 65031, 65097, 65243] 86339 .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf)) (.node [16, 56, 146, 292, 448, 65031, 65481] 86339 (.node [16, 56, 146, 292, 448, 65031, 65113] 0 .leaf .leaf) (.node [16, 56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf))))) (.node [32, 56, 146, 292, 448, 65031, 65097] 86339 (.node [32, 56, 146, 292, 316, 448, 65031, 65097] 0 (.node [32, 56, 128, 146, 292, 448, 65031, 65097] 86339 (.node [16, 186, 292, 448, 65031, 65097] 0 (.node [16, 146, 186, 292, 448, 65031, 65097] 0 (.node [16, 56, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [32, 56, 64, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 56, 146, 186, 292, 448, 65031, 65097] 86339 (.node [32, 56, 146, 178, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [32, 56, 146, 256, 292, 448, 65031, 65097] 86339 .leaf .leaf))) (.node [32, 56, 146, 292, 448, 504, 65031, 65097] 86339 (.node [32, 56, 146, 292, 448, 480, 65031, 65097] 86339 (.node [32, 56, 146, 292, 448, 466, 65031, 65097] 86339 (.node [32, 56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [32, 56, 146, 292, 448, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 56, 146, 292, 448, 65031, 65063, 65097] 86339 (.node [32, 56, 146, 292, 448, 65025, 65031, 65097] 86339 .leaf .leaf) (.node [32, 56, 146, 292, 448, 65031, 65087, 65097] 86339 .leaf .leaf)))) (.node [32, 56, 146, 292, 448, 65031, 65097, 65481] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65243] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65145] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65129] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf) .leaf) (.node [32, 56, 146, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [32, 56, 146, 292, 448, 65031, 65097, 65389] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [32, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf))) (.node [32, 56, 146, 448, 484, 65031, 65097] 86339 (.node [32, 56, 146, 292, 480, 65031, 65097] 0 (.node [32, 56, 146, 292, 448, 65031, 65481] 86339 .leaf .leaf) (.node [32, 56, 146, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [32, 56, 292, 448, 466, 65031, 65097] 86339 (.node [32, 56, 146, 448, 65031, 65097, 65389] 86339 .leaf .leaf) (.node [32, 146, 292, 316, 448, 65031, 65097] 0 .leaf .leaf))))))) (.node [56, 146, 292, 448, 484, 65031, 65097, 65319] 86339 (.node [56, 146, 256, 292, 316, 448, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 466, 65031, 65097] 86339 (.node [56, 128, 146, 292, 448, 65031, 65097] 86339 (.node [56, 64, 146, 292, 448, 65031, 65097, 65175] 86339 (.node [56, 64, 146, 186, 292, 448, 65031, 65097] 86339 (.node [56, 60, 146, 292, 448, 65031, 65097] 86339 (.node [56, 58, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 64, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 128, 146, 186, 292, 448, 65031, 65097] 86339 (.node [56, 64, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [56, 128, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 186, 256, 292, 448, 65031, 65097] 86339 (.node [56, 146, 150, 292, 448, 65031, 65097] 86339 (.node [56, 128, 146, 292, 448, 65031, 65097, 65319] 86339 (.node [56, 128, 146, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 178, 292, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 186, 292, 438, 448, 65031, 65097] 86339 (.node [56, 146, 186, 292, 316, 448, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 186, 292, 446, 448, 65031, 65097] 86339 .leaf .leaf)))) (.node [56, 146, 186, 292, 448, 65031, 65097, 65215] 86339 (.node [56, 146, 186, 292, 448, 65031, 65087, 65097] 86339 (.node [56, 146, 186, 292, 448, 506, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 504, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 484, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 448, 65025, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 186, 292, 448, 65031, 65097, 65145] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf) (.node [56, 146, 186, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf))) (.node [56, 146, 186, 292, 448, 65031, 65097, 65479] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097, 65319] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65275] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097, 65243] 86339 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 448, 65031, 65097, 65389] 86339 .leaf .leaf)) (.node [56, 146, 186, 292, 448, 65031, 65481] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097, 65481] 86339 .leaf .leaf) (.node [56, 146, 186, 448, 484, 65031, 65097] 86339 .leaf .leaf))))) (.node [56, 146, 292, 316, 448, 65031, 65097, 65319] 0 (.node [56, 146, 292, 316, 448, 484, 65031, 65097] 86339 (.node [56, 146, 292, 308, 448, 65031, 65097] 86339 (.node [56, 146, 256, 292, 448, 65031, 65097, 65319] 86339 (.node [56, 146, 256, 292, 448, 65031, 65097, 65175] 86339 (.node [56, 146, 256, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 294, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 316, 446, 448, 65031, 65097] 86339 (.node [56, 146, 292, 316, 438, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 316, 448, 466, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 316, 448, 65031, 65097, 65103] 86339 (.node [56, 146, 292, 316, 448, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 316, 448, 508, 65031, 65097] 86339 (.node [56, 146, 292, 316, 448, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65031, 65087, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 316, 448, 65031, 65097, 65175] 0 (.node [56, 146, 292, 316, 448, 65031, 65097, 65145] 86339 .leaf .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097, 65243] 86339 .leaf .leaf)))) (.node [56, 146, 292, 446, 448, 65031, 65097] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097, 65481] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097, 65405] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097, 65389] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097, 65343] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097, 65479] 86339 .leaf .leaf)) (.node [56, 146, 292, 438, 448, 65031, 65097, 65175] 86339 (.node [56, 146, 292, 316, 448, 65031, 65481] 86339 .leaf .leaf) (.node [56, 146, 292, 438, 448, 65031, 65097, 65319] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 466, 65031, 65097, 65175] 86339 (.node [56, 146, 292, 448, 452, 65031, 65097] 86339 (.node [56, 146, 292, 448, 450, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 464, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 480, 65031, 65097] 86339 (.node [56, 146, 292, 448, 466, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 484, 65031, 65097, 65175] 86339 .leaf .leaf)))))) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65463] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65145, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65063, 65097] 86339 (.node [56, 146, 292, 448, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 448, 506, 65031, 65097] 86339 (.node [56, 146, 292, 448, 504, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 448, 504, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 508, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65025, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 448, 65025, 65031, 65097, 65175] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65047, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65099] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65097, 65319] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65101] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65113] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65319] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65129] 86339 .leaf .leaf)))) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65481] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65319] 0 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65243] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65215] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65145, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65247] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65463] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65389] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65479] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65275] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65243, 65319] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65215] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65495] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65247] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65389] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65343] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65391] 86339 .leaf .leaf))))) (.node [56, 146, 292, 450, 65031, 65097] 0 (.node [56, 146, 292, 448, 65031, 65097, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65391] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65481] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65479] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65343] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65463] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65405] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65495] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65097, 65103, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65175, 65481] 86339 (.node [56, 146, 292, 448, 65031, 65113] 0 (.node [56, 146, 292, 448, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65319, 65481] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65097, 65175, 65319] 0 (.node [56, 146, 292, 448, 65097, 65103, 65319] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65097, 65175, 65479] 86339 .leaf .leaf)))) (.node [56, 186, 292, 448, 65031, 65097, 65243] 86339 (.node [56, 146, 448, 484, 65031, 65097, 65319] 86339 (.node [56, 146, 316, 448, 65031, 65097, 65319] 0 (.node [56, 146, 316, 448, 484, 65031, 65097] 86339 (.node [56, 146, 292, 480, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65031, 65097, 65175] 86339 .leaf .leaf)) (.node [56, 186, 292, 448, 466, 65031, 65097] 86339 (.node [56, 146, 448, 65031, 65097, 65319, 65389] 86339 .leaf .leaf) (.node [56, 186, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf))) (.node [146, 186, 292, 316, 448, 65031, 65097] 0 (.node [56, 292, 448, 466, 65031, 65097, 65175] 86339 (.node [56, 292, 316, 448, 466, 65031, 65097] 86339 .leaf .leaf) (.node [56, 292, 448, 466, 65031, 65097, 65319] 86339 .leaf .leaf)) (.node [146, 292, 316, 448, 504, 65031, 65097] 86339 (.node [146, 186, 292, 448, 65031, 65097, 65145] 86339 .leaf .leaf) (.node [146, 292, 316, 448, 65031, 65097, 65145] 86339 .leaf .leaf))))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit6 : bank6.inspect (audit minorT minorPairs 5 bank5)=true := by decide +kernel
theorem safe6 : knownSafe minorT 6 bank6 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ safe5 audit6
def bank7 : Cache := (.node [56, 146, 292, 448, 504, 65031, 65097] 86339 (.node [56, 128, 146, 292, 448, 65031, 65097] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 65031, 65097] 0 (.node [2, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [8, 56, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 64, 146, 292, 448, 65031, 65097] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 438, 448, 65031, 65097] 86339 (.node [56, 146, 256, 292, 448, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [56, 146, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65319] 0 (.node [56, 146, 292, 448, 65031, 65097, 65145] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65097] 86339 (.node [56, 146, 292, 448, 65025, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65243] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65481] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65389] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65481] 86339 .leaf .leaf)) (.node [56, 292, 448, 466, 65031, 65097] 86339 (.node [56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf) .leaf))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit7 : bank7.inspect (audit minorT minorPairs 6 bank6)=true := by decide +kernel
theorem safe7 : knownSafe minorT 7 bank7 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 _ _ safe6 audit7
def bank8 : Cache := (.node [56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit8 : bank8.inspect (audit minorT minorPairs 7 bank7)=true := by decide +kernel
theorem safe8 : knownSafe minorT 8 bank8 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 7 _ _ safe7 audit8
theorem lower : ¬ build basicOps minorT.toFinset 8 minorRaw.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := minorRaw.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : minorRaw.Nodup).filter _
  have hr : live basicOps minorT.toFinset 8 ws.toFinset := he.symm ▸ hrun
  have go := candidate_live minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 8 bank8 safe8 hnd hr
  have yes : minorRaw.sublists.any (candidate minorT minorPairs 8 bank8)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  have no : minorRaw.sublists.any (candidate minorT minorPairs 8 bank8)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end Minor0

namespace Minor1
def minorT := ([10, 65525] : List W)
def minorRaw := ([65031, 56, 448, 65097, 146, 292] : List W)
def minorPairs := pairList minorT 9
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def bank1 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (audit minorT minorPairs 0 bank0)=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ safe0 audit1
def bank2 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (audit minorT minorPairs 1 bank1)=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ safe1 audit2
def bank3 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (audit minorT minorPairs 2 bank2)=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ safe2 audit3
def bank4 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (audit minorT minorPairs 3 bank3)=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ safe3 audit4
def bank5 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit5 : bank5.inspect (audit minorT minorPairs 4 bank4)=true := by decide +kernel
theorem safe5 : knownSafe minorT 5 bank5 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ safe4 audit5
def bank6 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit6 : bank6.inspect (audit minorT minorPairs 5 bank5)=true := by decide +kernel
theorem safe6 : knownSafe minorT 6 bank6 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ safe5 audit6
def bank7 : Cache := (.node [56, 146, 292, 448, 65031, 65097] 81970 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit7 : bank7.inspect (audit minorT minorPairs 6 bank6)=true := by decide +kernel
theorem safe7 : knownSafe minorT 7 bank7 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 _ _ safe6 audit7
theorem lower : ¬ build basicOps minorT.toFinset 7 minorRaw.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := minorRaw.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : minorRaw.Nodup).filter _
  have hr : live basicOps minorT.toFinset 7 ws.toFinset := he.symm ▸ hrun
  have go := candidate_live minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 7 bank7 safe7 hnd hr
  have yes : minorRaw.sublists.any (candidate minorT minorPairs 7 bank7)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  have no : minorRaw.sublists.any (candidate minorT minorPairs 7 bank7)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end Minor1

namespace Minor2
def minorT := ([65035, 500] : List W)
def minorRaw := ([65031, 56, 448, 65097, 146, 292] : List W)
def minorPairs := pairList minorT 9
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def bank1 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (audit minorT minorPairs 0 bank0)=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ safe0 audit1
def bank2 : Cache := (.node [186, 500, 65031, 65097] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (audit minorT minorPairs 1 bank1)=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ safe1 audit2
def bank3 : Cache := (.node [56, 146, 484, 65031, 65099] 91186 (.node [16, 186, 484, 65031, 65097] 0 (.node [8, 146, 484, 65031, 65145] 82449 (.node [2, 56, 484, 65097, 65175] 91185 .leaf .leaf) .leaf) (.node [56, 146, 484, 65025, 65103] 82482 .leaf .leaf)) (.node [186, 292, 464, 65031, 65097] 0 (.node [56, 146, 500, 65031, 65097] 0 (.node [56, 146, 484, 65039, 65097] 82482 .leaf .leaf) .leaf) (.node [186, 308, 448, 65031, 65097] 0 .leaf .leaf)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (audit minorT minorPairs 2 bank2)=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ safe2 audit3
def bank4 : Cache := (.node [56, 146, 484, 504, 65031, 65097] 0 (.node [56, 146, 256, 484, 65031, 65097] 82482 (.node [16, 186, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 484, 65031, 65097] 91186 (.node [2, 56, 292, 448, 65097, 65175] 91185 (.node [2, 56, 146, 484, 65031, 65097] 0 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65319] 82482 .leaf .leaf)) (.node [8, 146, 292, 448, 65031, 65145] 82449 (.node [8, 56, 146, 484, 65031, 65097] 0 .leaf .leaf) (.node [16, 56, 146, 484, 65031, 65097] 0 .leaf .leaf))) (.node [56, 64, 146, 484, 65031, 65097] 82482 (.node [32, 146, 316, 448, 65031, 65097] 82482 (.node [32, 56, 146, 484, 65031, 65097] 82482 .leaf .leaf) (.node [56, 64, 146, 292, 65031, 65481] 82482 .leaf .leaf)) (.node [56, 128, 292, 466, 65031, 65097] 82482 (.node [56, 128, 146, 484, 65031, 65097] 82482 .leaf .leaf) (.node [56, 146, 186, 484, 65031, 65097] 0 .leaf .leaf)))) (.node [56, 146, 308, 448, 65031, 65097] 0 (.node [56, 146, 292, 464, 65031, 65097] 0 (.node [56, 146, 292, 448, 65031, 65099] 91186 (.node [56, 146, 292, 448, 65025, 65103] 82482 .leaf .leaf) (.node [56, 146, 292, 448, 65039, 65097] 82482 .leaf .leaf)) (.node [56, 146, 292, 484, 65031, 65481] 91186 (.node [56, 146, 292, 466, 65031, 65481] 90641 .leaf .leaf) (.node [56, 146, 292, 484, 65097, 65319] 91186 .leaf .leaf))) (.node [56, 146, 448, 484, 65031, 65481] 82482 (.node [56, 146, 316, 484, 65031, 65097] 0 (.node [56, 146, 316, 448, 65097, 65319] 82482 .leaf .leaf) (.node [56, 146, 438, 484, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 466, 484, 65031, 65097] 0 (.node [56, 146, 448, 484, 65097, 65319] 82482 .leaf .leaf) (.node [56, 146, 484, 502, 65031, 65097] 0 .leaf .leaf))))) (.node [56, 292, 448, 466, 65031, 65481] 82482 (.node [56, 146, 484, 65031, 65097, 65319] 0 (.node [56, 146, 484, 65031, 65097, 65103] 0 (.node [56, 146, 484, 65025, 65031, 65097] 82482 (.node [56, 146, 484, 508, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 484, 65031, 65087, 65097] 82482 .leaf .leaf)) (.node [56, 146, 484, 65031, 65097, 65175] 0 (.node [56, 146, 484, 65031, 65097, 65145] 0 .leaf .leaf) (.node [56, 146, 484, 65031, 65097, 65243] 91186 .leaf .leaf))) (.node [56, 146, 484, 65031, 65097, 65511] 0 (.node [56, 146, 484, 65031, 65097, 65479] 0 (.node [56, 146, 484, 65031, 65097, 65389] 0 .leaf .leaf) (.node [56, 146, 484, 65031, 65097, 65481] 0 .leaf .leaf)) (.node [56, 146, 484, 65031, 65481] 0 (.node [56, 146, 484, 65031, 65097, 65517] 0 .leaf .leaf) (.node [56, 146, 484, 65097, 65319] 0 .leaf .leaf)))) (.node [146, 292, 316, 484, 65031, 65097] 91186 (.node [56, 292, 466, 65031, 65481] 90641 (.node [56, 292, 466, 504, 65031, 65097] 0 (.node [56, 292, 466, 484, 65031, 65097] 91186 .leaf .leaf) (.node [56, 292, 466, 65031, 65097, 65481] 90641 .leaf .leaf)) (.node [56, 466, 484, 65031, 65097] 0 (.node [56, 448, 466, 484, 65031, 65097] 82482 .leaf .leaf) (.node [146, 292, 316, 448, 65097, 65319] 82482 .leaf .leaf))) (.node [146, 316, 448, 65097, 65319] 82482 (.node [146, 316, 448, 484, 65031, 65097] 82482 (.node [146, 316, 438, 448, 65031, 65097] 0 .leaf .leaf) (.node [146, 316, 448, 65031, 65097, 65319] 82482 .leaf .leaf)) (.node [292, 316, 448, 466, 65031, 65097] 82482 (.node [146, 316, 484, 65031, 65097] 0 .leaf .leaf) .leaf)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (audit minorT minorPairs 3 bank3)=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ safe3 audit4
def bank5 : Cache := (.node [56, 146, 292, 448, 65031, 65087, 65097] 82482 (.node [56, 146, 186, 292, 448, 65031, 65097] 0 (.node [16, 56, 146, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 65031, 65097] 91186 (.node [2, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [8, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)) (.node [56, 64, 146, 292, 448, 65031, 65097] 82482 (.node [32, 56, 146, 292, 448, 65031, 65097] 82482 .leaf .leaf) (.node [56, 128, 146, 292, 448, 65031, 65097] 82482 .leaf .leaf))) (.node [56, 146, 292, 448, 466, 65031, 65097] 0 (.node [56, 146, 292, 316, 448, 65031, 65097] 0 (.node [56, 146, 256, 292, 448, 65031, 65097] 82482 .leaf .leaf) (.node [56, 146, 292, 438, 448, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 504, 65031, 65097] 0 (.node [56, 146, 292, 448, 484, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65025, 65031, 65097] 82482 .leaf .leaf)))) (.node [56, 146, 292, 448, 65031, 65097, 65481] 0 (.node [56, 146, 292, 448, 65031, 65097, 65243] 91186 (.node [56, 146, 292, 448, 65031, 65097, 65145] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65389] 0 (.node [56, 146, 292, 448, 65031, 65097, 65319] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65479] 0 .leaf .leaf))) (.node [56, 146, 448, 484, 65031, 65097] 0 (.node [56, 146, 292, 448, 65097, 65319] 0 (.node [56, 146, 292, 448, 65031, 65481] 0 .leaf .leaf) (.node [56, 146, 292, 484, 65031, 65097] 0 .leaf .leaf)) (.node [56, 292, 448, 466, 65031, 65097] 0 (.node [56, 146, 484, 65031, 65097] 0 .leaf .leaf) (.node [146, 292, 316, 448, 65031, 65097] 0 .leaf .leaf)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit5 : bank5.inspect (audit minorT minorPairs 4 bank4)=true := by decide +kernel
theorem safe5 : knownSafe minorT 5 bank5 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ safe4 audit5
def bank6 : Cache := (.node [56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit6 : bank6.inspect (audit minorT minorPairs 5 bank5)=true := by decide +kernel
theorem safe6 : knownSafe minorT 6 bank6 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ safe5 audit6
theorem lower : ¬ build basicOps minorT.toFinset 6 minorRaw.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := minorRaw.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : minorRaw.Nodup).filter _
  have hr : live basicOps minorT.toFinset 6 ws.toFinset := he.symm ▸ hrun
  have go := candidate_live minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 bank6 safe6 hnd hr
  have yes : minorRaw.sublists.any (candidate minorT minorPairs 6 bank6)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  have no : minorRaw.sublists.any (candidate minorT minorPairs 6 bank6)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end Minor2

namespace Minor3
def minorT := ([65333, 202] : List W)
def minorRaw := ([65295, 240, 65297, 34, 68, 136] : List W)
def minorPairs := pairList minorT 8
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def bank1 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (audit minorT minorPairs 0 bank0)=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ safe0 audit1
def bank2 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (audit minorT minorPairs 1 bank1)=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ safe1 audit2
def bank3 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (audit minorT minorPairs 2 bank2)=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ safe2 audit3
def bank4 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (audit minorT minorPairs 3 bank3)=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ safe3 audit4
def bank5 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit5 : bank5.inspect (audit minorT minorPairs 4 bank4)=true := by decide +kernel
theorem safe5 : knownSafe minorT 5 bank5 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ safe4 audit5
def bank6 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit6 : bank6.inspect (audit minorT minorPairs 5 bank5)=true := by decide +kernel
theorem safe6 : knownSafe minorT 6 bank6 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ safe5 audit6
def bank7 : Cache := (.node [34, 68, 136, 240, 65295, 65297] 90451 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit7 : bank7.inspect (audit minorT minorPairs 6 bank6)=true := by decide +kernel
theorem safe7 : knownSafe minorT 7 bank7 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 _ _ safe6 audit7
theorem lower : ¬ build basicOps minorT.toFinset 7 minorRaw.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := minorRaw.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : minorRaw.Nodup).filter _
  have hr : live basicOps minorT.toFinset 7 ws.toFinset := he.symm ▸ hrun
  have go := candidate_live minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 7 bank7 safe7 hnd hr
  have yes : minorRaw.sublists.any (candidate minorT minorPairs 7 bank7)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  have no : minorRaw.sublists.any (candidate minorT minorPairs 7 bank7)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end Minor3

namespace Minor4
def minorT := ([10, 65525] : List W)
def minorRaw := ([65479, 56, 65481, 18, 36] : List W)
def minorPairs := pairList minorT 6
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def bank1 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (audit minorT minorPairs 0 bank0)=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ safe0 audit1
def bank2 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (audit minorT minorPairs 1 bank1)=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ safe1 audit2
def bank3 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (audit minorT minorPairs 2 bank2)=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ safe2 audit3
def bank4 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (audit minorT minorPairs 3 bank3)=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ safe3 audit4
def bank5 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit5 : bank5.inspect (audit minorT minorPairs 4 bank4)=true := by decide +kernel
theorem safe5 : knownSafe minorT 5 bank5 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ safe4 audit5
def bank6 : Cache := (.node [18, 36, 56, 65479, 65481] 81970 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit6 : bank6.inspect (audit minorT minorPairs 5 bank5)=true := by decide +kernel
theorem safe6 : knownSafe minorT 6 bank6 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ safe5 audit6
theorem lower : ¬ build basicOps minorT.toFinset 6 minorRaw.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := minorRaw.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : minorRaw.Nodup).filter _
  have hr : live basicOps minorT.toFinset 6 ws.toFinset := he.symm ▸ hrun
  have go := candidate_live minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 bank6 safe6 hnd hr
  have yes : minorRaw.sublists.any (candidate minorT minorPairs 6 bank6)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  have no : minorRaw.sublists.any (candidate minorT minorPairs 6 bank6)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end Minor4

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

def moves (ws : List W) := (pairs ws).flatMap fun (a,b,r) =>
  (ops a b).flatMap fun z => if ws.contains z then [] else (keepChoices a b r).map (z::·)
theorem moves_spec (ws : List W) (next : List W → Bool) :
    stepTest ws next=true ↔ ∃ xs∈moves ws, next xs=true := by
  simp only [stepTest, moves, List.any_eq_true, List.mem_flatMap, List.mem_map, Prod.exists,
    Bool.and_eq_true]
  constructor
  · rintro ⟨a,b,r,hm,z,hz,hn,kept,hk,ht⟩
    refine ⟨z::kept,⟨a,b,r,hm,z,hz,?_⟩,ht⟩
    have no : ws.contains z=false := by simpa using hn
    simp only [no,Bool.false_eq_true,if_false,List.mem_map]
    exact ⟨kept,hk,rfl⟩
  · rintro ⟨xs,⟨a,b,r,hm,z,hz,hk⟩,ht⟩
    by_cases old : ws.contains z=true
    · simp only [if_pos old,List.not_mem_nil] at hk
    · have no : ws.contains z=false := Bool.eq_false_iff.mpr old
      simp only [no,Bool.false_eq_true,if_false,List.mem_map] at hk
      obtain ⟨kept,hke,rfl⟩ := hk
      exact ⟨a,b,r,hm,z,hz,by rw [no] <;> rfl,kept,hke,ht⟩

def zipReject (cut : Nat → List W → Bool) : List Nat → List (List W) → Bool
  | [], [] => true
  | h::hs,w::ws => cut h w && zipReject cut hs ws
  | _,_ => false
theorem zipReject_mem (cut : Nat → List W → Bool) {hs : List Nat} {ws : List (List W)}
    (h : zipReject cut hs ws=true) {w : List W} (hm : w∈ws) : ∃ tag,cut tag w=true := by
  induction hs generalizing ws with
  | nil => cases ws <;> simp_all [zipReject]
  | cons t ts ih =>
    cases ws with
    | nil => simp at hm
    | cons a as =>
      have ok := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hm with rfl|hrest
      · exact ⟨t,ok.1⟩
      · exact ih ok.2 hrest

def nodeTest (T : List W) (ps : List (Nat×Nat)) (k : Nat) (prev : Cache)
    (tags : Nat → List Nat) (cut : Nat → List W → Bool) (ws : List W) (i : Nat) :=
  !(finalBank T ws) && zipReject cut (tags i) ((moves ws).filter (candidate T ps k prev))
theorem certifiedNode (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (k : Nat) (prev next : Cache)
    (old : knownSafe T k prev) (tags : Nat → List Nat) (cut : Nat → List W → Bool)
    (sound : ∀ tag ws, cut tag ws=true → ¬live basicOps T.toFinset k ws.toFinset)
    (ok : next.inspect (nodeTest T ps k prev tags cut)=true) : knownSafe T (k+1) next := by
  intro ws hit hn h
  obtain ⟨i,good⟩ := Cache.sound ok ws hit
  have checked := Bool.and_eq_true_iff.mp good
  by_cases done : ws.toFinset=T.toFinset
  · have e := finalBank_true done
    simpa [e] using checked.1
  · classical
    have yes := stepTest_pos hn h done
      (fun xs => decide (xs.Nodup ∧ live basicOps T.toFinset k xs.toFinset))
      (fun xs hh hr => decide_eq_true ⟨hh,hr⟩)
    obtain ⟨xs,hm,test⟩ := (moves_spec _ _).mp yes
    obtain ⟨hnd,hl⟩ := of_decide_eq_true test
    have could := candidate_live T ps hp nc k prev old hnd hl
    obtain ⟨tag,rr⟩ := zipReject_mem cut checked.2 (List.mem_filter.mpr ⟨hm,could⟩)
    exact sound tag xs rr hl

def limbs64 : List Nat → Nat
  | [] => 0
  | a::t => a + (limbs64 t <<< 64)
def digits (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => (x % (2^width)) :: digits width n (x >>> width)
def fieldMenu (i : Nat) : List (Nat × Nat) :=
  (digits 8 (i % 256) (i >>> 8)).map fun q => (q >>> 4,q % 16)
def fieldHints (i : Nat) : List Nat :=
  let remaining := i  >>>  (8 * (1 + i % 256))
  digits 7 (remaining % 256) (remaining >>> 8)
def enoughSpace (T : List W) (ps : List (Nat × Nat)) : Bool :=
  ps.all fun ij => T.any (unitSep ij.1 ij.2)
theorem enoughSpace_ok (T : List W) (ps : List (Nat × Nat)) (h : enoughSpace T ps=true) :
    validPairs T.toFinset ps := by
  intro ij hi
  obtain ⟨w,hw,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp h ij hi)
  exact ⟨w,List.mem_toFinset.mpr hw,yes⟩
def nodeTestFields (T : List W) (k : Nat) (prev : Cache)
    (cut : Nat → List W → Bool) (ws : List W) (i : Nat) :=
  let ps := fieldMenu i
  !(finalBank T ws) && enoughSpace T ps &&
    zipReject cut (fieldHints i) ((moves ws).filter (candidate T ps k prev))
theorem certifiedNodeFields (T : List W)
    (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (k : Nat) (prev next : Cache)
    (old : knownSafe T k prev) (cut : Nat → List W → Bool)
    (sound : ∀ tag ws, cut tag ws=true → ¬live basicOps T.toFinset k ws.toFinset)
    (ok : next.inspect (nodeTestFields T k prev cut)=true) : knownSafe T (k+1) next := by
  intro ws hit hn h
  obtain ⟨i,good⟩ := Cache.sound ok ws hit
  have checked := Bool.and_eq_true_iff.mp good
  have both := Bool.and_eq_true_iff.mp checked.1
  by_cases done : ws.toFinset=T.toFinset
  · have e := finalBank_true done
    simpa [e] using both.1
  · classical
    have yes := stepTest_pos hn h done
      (fun xs => decide (xs.Nodup ∧ live basicOps T.toFinset k xs.toFinset))
      (fun xs hh hr => decide_eq_true ⟨hh,hr⟩)
    obtain ⟨xs,hm,test⟩ := (moves_spec _ _).mp yes
    obtain ⟨hnd,hl⟩ := of_decide_eq_true test
    have could := candidate_live T (fieldMenu i) (enoughSpace_ok T _ both.2) nc k prev old hnd hl
    obtain ⟨tag,rr⟩ := zipReject_mem cut checked.2 (List.mem_filter.mpr ⟨hm,could⟩)
    exact sound tag xs rr hl

def cutMain : Nat → Nat → List W → Bool
  | 0, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68396156772 ws
  | 1, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68123184024 ws
  | 2, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68412936993 ws
  | 3, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68396155680 ws
  | 4, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68156744466 ws
  | 5, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68123181840 ws
  | 6, k, ws => Wide.chartCheck targets Minor4.minorT Minor4.minorRaw k 7 6 15363477 ws
  | 7, k, ws => Wide.chartCheck targets Minor4.minorT Minor4.minorRaw k 7 6 1659558 ws
  | 8, k, ws => Wide.chartCheck targets Minor4.minorT Minor4.minorRaw k 7 6 12228453 ws
  | 9, k, ws => Wide.chartCheck targets Minor4.minorT Minor4.minorRaw k 7 6 9020502 ws
  | 10, k, ws => Wide.chartCheck targets Minor3.minorT Minor3.minorRaw k 8 8 3932346705 ws
  | 11, k, ws => Wide.chartCheck targets Minor1.minorT Minor1.minorRaw k 8 9 68412938085 ws
  | 12, k, ws => Wide.chartCheck targets Minor1.minorT Minor1.minorRaw k 8 9 311010390 ws
  | 13, k, ws => Wide.chartCheck targets Minor3.minorT Minor3.minorRaw k 8 8 3130553940 ws
  | 14, k, ws => Wide.chartCheck targets Minor0.minorT Minor0.minorRaw k 9 9 63831639636 ws
  | 15, k, ws => Wide.chartCheck targets Minor0.minorT Minor0.minorRaw k 9 9 49184909649 ws
  | 16, k, ws => checkCut targets k ws true 21281
  | 17, k, ws => checkCut targets k ws true 21313
  | 18, k, ws => checkCut targets k ws true 21345
  | 19, k, ws => checkCut targets k ws true 30017
  | 20, k, ws => checkCut targets k ws true 21377
  | 21, k, ws => checkCut targets k ws true 21393
  | 22, k, ws => checkCut targets k ws true 21394
  | 23, k, ws => checkCut targets k ws true 21398
  | 24, k, ws => checkCut targets k ws true 30100
  | 25, k, ws => checkCut targets k ws true 30102
  | 26, k, ws => checkCut targets k ws true 41761
  | 27, k, ws => checkCut targets k ws true 41794
  | 28, k, ws => checkCut targets k ws true 41825
  | 29, k, ws => checkCut targets k ws true 41826
  | 30, k, ws => checkCut targets k ws true 42337
  | 31, k, ws => checkCut targets k ws true 41858
  | 32, k, ws => checkCut targets k ws true 42374
  | 33, k, ws => checkCut targets k ws true 42886
  | 34, k, ws => checkCut targets k ws true 41874
  | 35, k, ws => checkCut targets k ws true 42386
  | 36, k, ws => checkCut targets k ws true 42388
  | 37, k, ws => checkCut targets k ws true 42390
  | 38, k, ws => checkCut targets k ws true 42902
  | 39, k, ws => checkCut targets k ws true 46486
  | 40, k, ws => checkCut targets k ws true 47746
  | 41, k, ws => checkCut targets k ws true 47750
  | 42, k, ws => checkCut targets k ws true 49936
  | 43, k, ws => checkCut targets k ws true 49952
  | 44, k, ws => checkCut targets k ws true 50497
  | 45, k, ws => checkCut targets k ws true 50564
  | 46, k, ws => checkCut targets k ws true 50566
  | 47, k, ws => checkCut targets k ws true 51076
  | 48, k, ws => checkCut targets k ws true 51842
  | 49, k, ws => checkCut targets k ws true 51844
  | 50, k, ws => checkCut targets k ws true 51860
  | 51, k, ws => checkCut targets k ws true 54049
  | 52, k, ws => checkCut targets k ws true 54593
  | 53, k, ws => checkCut targets k ws true 54625
  | 54, k, ws => checkCut targets k ws true 55958
  | 55, k, ws => checkCut targets k ws true 58774
  | 56, k, ws => checkCut targets k ws true 60034
  | 57, k, ws => checkCut targets k ws true 60050
  | _, k, ws => false
theorem cutMain_ok (tag k : Nat) (ws : List W) (hh : cutMain tag k ws=true) : ¬live basicOps targets.toFinset k ws.toFinset := by
  by_cases lim : tag < 58
  · interval_cases tag <;> first
    | exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor0.lower (nonconstantList _ (by decide +kernel)) hh
    | exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor1.lower (nonconstantList _ (by decide +kernel)) hh
    | exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor2.lower (nonconstantList _ (by decide +kernel)) hh
    | exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor3.lower (nonconstantList _ (by decide +kernel)) hh
    | exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor4.lower (nonconstantList _ (by decide +kernel)) hh
    | exact checkCut_sound _ _ _ _ _ hh
  · have e : ∃ n, tag=n+58 := ⟨tag-58,by omega⟩
    obtain ⟨n,rfl⟩ := e
    simp [cutMain] at hh
namespace ExtraPrice
abbrev T := Minor0.minorT
abbrev ps := Minor0.minorPairs
theorem inspectBranch (p : List W → Nat → Bool) (w : List W) (n : Nat) (l r : Cache)
    (hn : p w n=true) (hl : l.inspect p=true) (hr : r.inspect p=true) :
    (Cache.node w n l r).inspect p=true := by simp only [Cache.inspect,hn,hl,hr,Bool.and_self]
def bank0 : Cache := .leaf
theorem safe0 : knownSafe T 0 bank0 := by intro w h; simp [bank0,Cache.contains] at h
def bank1 : Cache := .leaf
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank1_ok : bank1.inspect (audit T ps 0 bank0)=true := by decide +kernel
theorem safe1 : knownSafe T 1 bank1 := safe_layer T ps (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ safe0 bank1_ok
def bank2 : Cache := (.node [316, 482, 65031, 65113] 0 (.node [60, 482, 65097, 65175] 0 (.node [56, 482, 65101, 65175] 0 .leaf .leaf) .leaf) (.node [316, 482, 65097, 65175] 0 (.node [316, 482, 65047, 65097] 0 .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank2_ok : bank2.inspect (audit T ps 1 bank1)=true := by decide +kernel
theorem safe2 : knownSafe T 2 bank2 := safe_layer T ps (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ safe1 bank2_ok
def bank3L : Cache := (.node [32, 316, 482, 65097, 65175] 0 (.node [16, 316, 482, 65031, 65097] 0 (.node [2, 316, 480, 65097, 65175] 0 (.node [2, 316, 480, 65031, 65113] 0 (.node [2, 60, 480, 65097, 65175] 0 (.node [2, 56, 480, 65101, 65175] 0 .leaf .leaf) .leaf) (.node [2, 316, 480, 65047, 65097] 0 .leaf .leaf)) (.node [4, 56, 482, 65097, 65175] 0 (.node [2, 316, 482, 65097, 65175] 0 .leaf .leaf) (.node [8, 292, 450, 65145, 65175] 86305 .leaf .leaf))) (.node [32, 60, 450, 65097, 65175] 0 (.node [20, 186, 448, 65097, 65319] 90417 (.node [18, 316, 480, 65031, 65097] 86337 .leaf .leaf) (.node [32, 56, 450, 65101, 65175] 0 .leaf .leaf)) (.node [32, 316, 450, 65047, 65097] 0 (.node [32, 316, 450, 65031, 65113] 0 .leaf .leaf) (.node [32, 316, 450, 65097, 65175] 0 .leaf .leaf)))) (.node [56, 146, 480, 65031, 65357] 86337 (.node [34, 316, 448, 65097, 65175] 0 (.node [34, 316, 448, 65031, 65113] 0 (.node [34, 60, 448, 65097, 65175] 0 (.node [34, 56, 448, 65101, 65175] 0 .leaf .leaf) .leaf) (.node [34, 316, 448, 65047, 65097] 0 .leaf .leaf)) (.node [36, 56, 450, 65097, 65175] 86323 (.node [34, 316, 482, 65097, 65175] 0 .leaf .leaf) (.node [56, 146, 480, 65031, 65101] 86337 .leaf .leaf))) (.node [56, 292, 450, 65031, 65241] 86323 (.node [56, 146, 482, 65101, 65319] 0 (.node [56, 146, 480, 65101, 65319] 86337 .leaf .leaf) (.node [56, 292, 450, 65031, 65113] 86323 .leaf .leaf)) (.node [56, 292, 450, 65117, 65175] 91443 (.node [56, 292, 450, 65097, 65175] 86323 .leaf .leaf) (.node [56, 292, 482, 65097, 65175] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank3L_ok : bank3L.inspect (audit T ps 2 bank2)=true := by decide +kernel
def bank3R : Cache := (.node [146, 504, 65101, 65343, 65511] 86337 (.node [146, 316, 480, 65025, 65103] 86337 (.node [56, 466, 65087, 65101, 65511] 86337 (.node [56, 466, 65029, 65101, 65511] 86337 (.node [56, 466, 484, 65031, 65117] 90433 (.node [56, 466, 480, 65031, 65101] 86337 .leaf .leaf) .leaf) (.node [56, 466, 65031, 65101, 65511] 86337 .leaf .leaf)) (.node [56, 482, 65097, 65175, 65389] 0 (.node [56, 466, 65101, 65319, 65511] 86337 .leaf .leaf) (.node [130, 316, 480, 65097, 65175] 0 .leaf .leaf))) (.node [146, 316, 482, 65031, 65097] 0 (.node [146, 316, 480, 65031, 65117] 90433 (.node [146, 316, 480, 65031, 65097] 86337 .leaf .leaf) (.node [146, 316, 480, 65097, 65159] 86337 .leaf .leaf)) (.node [146, 504, 65087, 65101, 65511] 86337 (.node [146, 316, 482, 65097, 65175] 0 .leaf .leaf) (.node [146, 504, 65087, 65357, 65511] 86337 .leaf .leaf)))) (.node [316, 450, 482, 65097, 65175] 0 (.node [292, 316, 482, 65097, 65175] 0 (.node [288, 316, 450, 65097, 65175] 0 (.node [186, 316, 482, 65097, 65175] 0 (.node [162, 316, 448, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [292, 312, 450, 65097, 65175] 86323 .leaf .leaf)) (.node [292, 506, 65087, 65241, 65479] 86323 (.node [292, 506, 65087, 65113, 65479] 86323 .leaf .leaf) (.node [316, 448, 482, 65097, 65175] 0 .leaf .leaf))) (.node [316, 482, 65097, 65175] 0 (.node [316, 482, 65031, 65097, 65175] 0 (.node [316, 480, 482, 65097, 65175] 0 .leaf .leaf) (.node [316, 482, 65031, 65097, 65243] 0 .leaf .leaf)) (.node [316, 498, 65097, 65175, 65511] 0 (.node [316, 486, 506, 65097, 65175] 0 .leaf .leaf) (.node [316, 506, 65097, 65175, 65511] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank3R_ok : bank3R.inspect (audit T ps 2 bank2)=true := by decide +kernel
def bank3 : Cache := .node [56, 316, 482, 65097, 65175] 0 bank3L bank3R
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank3_ok : bank3.inspect (audit T ps 2 bank2)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank3L_ok bank3R_ok
theorem safe3 : knownSafe T 3 bank3 := safe_layer T ps (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ safe2 bank3_ok
def bank4LLLLL : Cache := (.node [2, 56, 292, 482, 65097, 65175] 0 (.node [2, 56, 292, 448, 65031, 65497] 86323 (.node [2, 32, 316, 448, 65097, 65175] 0 (.node [2, 16, 316, 480, 65031, 65097] 0 (.node [2, 4, 56, 480, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [2, 56, 292, 448, 65031, 65113] 86323 (.node [2, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf)) (.node [2, 56, 292, 450, 65097, 65175] 86339 (.node [2, 56, 292, 450, 65031, 65113] 91443 (.node [2, 56, 292, 448, 65097, 65175] 86323 .leaf .leaf) .leaf) (.node [2, 56, 292, 480, 65097, 65175] 0 .leaf .leaf))) (.node [2, 56, 448, 65101, 65247, 65319] 86337 (.node [2, 56, 448, 484, 65031, 65113] 86323 (.node [2, 56, 448, 466, 65101, 65319] 86337 (.node [2, 56, 316, 480, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [2, 56, 448, 65101, 65243, 65319] 86337 .leaf .leaf)) (.node [2, 58, 292, 448, 65031, 65113] 86323 (.node [2, 56, 480, 65097, 65175, 65389] 0 (.node [2, 56, 466, 484, 65031, 65101] 91443 .leaf .leaf) .leaf) (.node [2, 146, 316, 480, 65031, 65097] 0 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLLLL_ok : bank4LLLLL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LLLLR : Cache := (.node [4, 56, 146, 448, 65097, 65319] 86337 (.node [2, 316, 480, 65031, 65097, 65243] 0 (.node [2, 292, 316, 480, 65097, 65175] 0 (.node [2, 186, 292, 448, 65031, 65113] 86323 (.node [2, 146, 316, 482, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [2, 316, 480, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [4, 34, 56, 448, 65097, 65175] 0 (.node [4, 32, 56, 450, 65097, 65175] 0 (.node [2, 316, 480, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [4, 56, 128, 466, 65097, 65319] 86337 .leaf .leaf))) (.node [4, 56, 146, 480, 65031, 65101] 86337 (.node [4, 56, 146, 450, 65097, 65319] 86337 (.node [4, 56, 146, 448, 65113, 65319] 90433 (.node [4, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 480, 65031, 65097] 86337 .leaf .leaf)) (.node [4, 56, 146, 482, 65097, 65319] 0 (.node [4, 56, 146, 480, 65101, 65319] 86337 (.node [4, 56, 146, 480, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 484, 65031, 65497] 90401 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLLLR_ok : bank4LLLLR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LLLL : Cache := .node [2, 146, 316, 480, 65097, 65175] 0 bank4LLLLL bank4LLLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLLL_ok : bank4LLLL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LLLLL_ok bank4LLLLR_ok
def bank4LLLRL : Cache := (.node [4, 56, 466, 65025, 65097, 65511] 86337 (.node [4, 56, 466, 484, 65031, 65097] 86337 (.node [4, 56, 450, 486, 65097, 65175] 86339 (.node [4, 56, 450, 484, 65097, 65175] 86339 (.node [4, 56, 448, 466, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 466, 480, 65031, 65097] 86337 .leaf .leaf)) (.node [4, 56, 466, 484, 65101, 65319] 86337 (.node [4, 56, 466, 484, 65031, 65113] 90433 (.node [4, 56, 466, 484, 65031, 65101] 86337 .leaf .leaf) .leaf) (.node [4, 56, 466, 486, 65031, 65097] 86339 .leaf .leaf))) (.node [4, 56, 466, 65097, 65319, 65511] 86337 (.node [4, 56, 466, 65087, 65097, 65511] 86337 (.node [4, 56, 466, 65031, 65101, 65511] 86337 (.node [4, 56, 466, 65031, 65097, 65511] 86337 .leaf .leaf) .leaf) (.node [4, 56, 466, 65097, 65175, 65511] 86337 .leaf .leaf)) (.node [4, 60, 146, 480, 65097, 65319] 86337 (.node [4, 60, 146, 480, 65031, 65097] 86337 (.node [4, 56, 466, 65097, 65319, 65517] 86337 .leaf .leaf) .leaf) (.node [4, 146, 316, 480, 65031, 65097] 86337 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLLRL_ok : bank4LLLRL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LLLRR : Cache := (.node [8, 146, 316, 480, 65031, 65097] 86337 (.node [8, 56, 146, 448, 65029, 65319] 86337 (.node [4, 186, 448, 484, 65031, 65113] 90417 (.node [4, 186, 292, 448, 65031, 65113] 90417 (.node [4, 146, 504, 65097, 65343, 65511] 86337 .leaf .leaf) .leaf) (.node [6, 56, 292, 450, 65097, 65175] 86339 .leaf .leaf)) (.node [8, 56, 448, 466, 65101, 65319] 86337 (.node [8, 56, 292, 450, 65097, 65175] 86339 (.node [8, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [8, 56, 466, 484, 65031, 65101] 86337 .leaf .leaf))) (.node [16, 56, 146, 448, 65101, 65319] 91441 (.node [16, 34, 316, 448, 65031, 65097] 0 (.node [16, 32, 316, 450, 65031, 65097] 0 (.node [12, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [16, 42, 292, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [16, 56, 292, 450, 65031, 65113] 86323 (.node [16, 56, 292, 450, 65031, 65097] 86323 (.node [16, 56, 186, 448, 65101, 65319] 90417 .leaf .leaf) .leaf) (.node [16, 56, 292, 450, 65047, 65097] 86323 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLLRR_ok : bank4LLLRR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LLLR : Cache := .node [4, 146, 504, 65087, 65097, 65511] 86337 bank4LLLRL bank4LLLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLLR_ok : bank4LLLR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LLLRL_ok bank4LLLRR_ok
def bank4LLL : Cache := .node [4, 56, 292, 450, 65097, 65175] 86339 bank4LLLL bank4LLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLL_ok : bank4LLL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LLLL_ok bank4LLLR_ok
def bank4LLRLL : Cache := (.node [16, 186, 448, 65097, 65101, 65319] 90417 (.node [16, 146, 316, 480, 65031, 65097] 86339 (.node [16, 56, 484, 498, 65031, 65097] 86339 (.node [16, 56, 466, 484, 65031, 65101] 91443 (.node [16, 56, 448, 466, 65101, 65319] 91441 .leaf .leaf) .leaf) (.node [16, 146, 186, 448, 65101, 65319] 91441 .leaf .leaf)) (.node [16, 186, 292, 480, 65031, 65097] 86323 (.node [16, 186, 292, 448, 65031, 65113] 86323 (.node [16, 186, 292, 448, 65031, 65101] 90417 .leaf .leaf) .leaf) (.node [16, 186, 448, 484, 65031, 65101] 90417 .leaf .leaf))) (.node [20, 56, 146, 484, 65031, 65481] 90401 (.node [16, 316, 480, 498, 65031, 65097] 86339 (.node [16, 292, 506, 65087, 65097, 65479] 86323 (.node [16, 186, 448, 65101, 65319] 90417 .leaf .leaf) .leaf) (.node [20, 56, 146, 448, 65097, 65319] 91441 .leaf .leaf)) (.node [20, 146, 316, 480, 65031, 65097] 0 (.node [20, 56, 466, 484, 65031, 65097] 0 (.node [20, 56, 292, 450, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [20, 186, 292, 448, 65031, 65097] 90417 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLRLL_ok : bank4LLRLL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LLRLR : Cache := (.node [32, 56, 146, 480, 65101, 65319] 90433 (.node [32, 56, 146, 448, 65031, 65357] 86337 (.node [24, 186, 292, 448, 65031, 65113] 86323 (.node [24, 178, 292, 448, 65031, 65113] 86339 (.node [24, 56, 146, 448, 65101, 65319] 91441 .leaf .leaf) .leaf) (.node [32, 56, 146, 448, 65031, 65101] 86337 .leaf .leaf)) (.node [32, 56, 146, 448, 65101, 65319] 86337 (.node [32, 56, 146, 448, 65063, 65101] 86337 (.node [32, 56, 146, 448, 65031, 65485] 86337 .leaf .leaf) .leaf) (.node [32, 56, 146, 480, 65031, 65101] 90433 .leaf .leaf))) (.node [32, 56, 448, 466, 65101, 65319] 86337 (.node [32, 56, 316, 450, 65097, 65175] 0 (.node [32, 56, 292, 482, 65097, 65175] 0 (.node [32, 56, 292, 450, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [32, 56, 448, 466, 65031, 65101] 86337 .leaf .leaf)) (.node [32, 60, 146, 448, 65101, 65319] 86337 (.node [32, 56, 466, 484, 65031, 65101] 90433 (.node [32, 56, 450, 65097, 65175, 65389] 0 .leaf .leaf) .leaf) (.node [32, 146, 316, 448, 65031, 65097] 86337 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLRLR_ok : bank4LLRLR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LLRL : Cache := .node [20, 186, 448, 484, 65031, 65097] 90417 bank4LLRLL bank4LLRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLRL_ok : bank4LLRL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LLRLL_ok bank4LLRLR_ok
def bank4LLRRL : Cache := (.node [34, 56, 292, 448, 65097, 65175] 0 (.node [32, 292, 316, 450, 65097, 65175] 0 (.node [32, 146, 316, 482, 65031, 65097] 0 (.node [32, 146, 316, 480, 65031, 65097] 86339 (.node [32, 146, 316, 450, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [32, 186, 292, 448, 65031, 65113] 86323 .leaf .leaf)) (.node [32, 316, 450, 65097, 65175] 0 (.node [32, 316, 450, 65031, 65097, 65243] 0 (.node [32, 316, 450, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [34, 56, 146, 448, 65101, 65319] 0 .leaf .leaf))) (.node [34, 146, 316, 448, 65097, 65175] 0 (.node [34, 56, 448, 65097, 65175, 65389] 0 (.node [34, 56, 316, 448, 65097, 65175] 0 (.node [34, 56, 292, 482, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [34, 146, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [34, 292, 316, 448, 65097, 65175] 0 (.node [34, 186, 316, 448, 65097, 65175] 0 (.node [34, 146, 316, 482, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [34, 316, 448, 65031, 65097, 65175] 0 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLRRL_ok : bank4LLRRL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LLRRR : Cache := (.node [56, 64, 146, 448, 65101, 65319] 86337 (.node [56, 58, 292, 448, 65031, 65113] 86323 (.node [42, 56, 292, 448, 65097, 65175] 86323 (.node [36, 56, 146, 448, 65101, 65319] 86337 (.node [34, 316, 448, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [48, 146, 316, 480, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 60, 466, 484, 65031, 65101] 86339 (.node [56, 60, 448, 466, 65101, 65319] 86337 (.node [56, 60, 146, 480, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 60, 466, 65031, 65097, 65511] 86339 .leaf .leaf))) (.node [56, 68, 466, 484, 65031, 65101] 86337 (.node [56, 64, 466, 484, 65031, 65101] 86337 (.node [56, 64, 448, 466, 65101, 65319] 86337 (.node [56, 64, 292, 450, 65097, 65175] 86323 .leaf .leaf) .leaf) (.node [56, 68, 146, 448, 65101, 65319] 86337 .leaf .leaf)) (.node [56, 128, 146, 448, 65101, 65319] 86337 (.node [56, 72, 292, 450, 65097, 65175] 86339 (.node [56, 72, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 128, 146, 466, 65101, 65319] 86337 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLRRR_ok : bank4LLRRR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LLRR : Cache := .node [34, 316, 448, 65031, 65097, 65243] 0 bank4LLRRL bank4LLRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLRR_ok : bank4LLRR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LLRRL_ok bank4LLRRR_ok
def bank4LLR : Cache := .node [32, 146, 316, 450, 65031, 65097] 0 bank4LLRL bank4LLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLR_ok : bank4LLR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LLRL_ok bank4LLRR_ok
def bank4LL : Cache := .node [16, 56, 292, 450, 65097, 65175] 86323 bank4LLL bank4LLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LL_ok : bank4LL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LLL_ok bank4LLR_ok
def bank4LRLLL : Cache := (.node [56, 134, 292, 450, 65097, 65175] 86339 (.node [56, 130, 292, 448, 65097, 65175] 86323 (.node [56, 128, 466, 65101, 65319] 86337 (.node [56, 128, 466, 484, 65031, 65101] 86337 (.node [56, 128, 448, 466, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 130, 292, 448, 65031, 65113] 86323 (.node [56, 130, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf)) (.node [56, 130, 292, 466, 65097, 65175] 86339 (.node [56, 130, 292, 464, 65031, 65097] 86323 (.node [56, 130, 292, 450, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 130, 292, 480, 65097, 65175] 0 .leaf .leaf))) (.node [56, 146, 148, 448, 65097, 65319] 91441 (.node [56, 144, 292, 450, 65031, 65241] 86323 (.node [56, 144, 292, 450, 65031, 65097] 86323 (.node [56, 144, 146, 448, 65101, 65319] 91441 .leaf .leaf) .leaf) (.node [56, 144, 292, 450, 65097, 65175] 86323 .leaf .leaf)) (.node [56, 146, 186, 448, 65101, 65319] 91441 (.node [56, 146, 178, 448, 65101, 65319] 0 (.node [56, 146, 160, 448, 65031, 65101] 86337 .leaf .leaf) .leaf) (.node [56, 146, 190, 448, 65101, 65319] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRLLL_ok : bank4LRLLL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LRLLR : Cache := (.node [56, 146, 288, 452, 65031, 65097] 86337 (.node [56, 146, 260, 480, 65031, 65097] 86337 (.node [56, 146, 258, 448, 65101, 65319] 86337 (.node [56, 146, 256, 448, 65101, 65319] 86337 (.node [56, 146, 192, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 260, 448, 65101, 65319] 86337 .leaf .leaf)) (.node [56, 146, 288, 448, 65031, 65485] 86337 (.node [56, 146, 288, 448, 65031, 65101] 86337 (.node [56, 146, 260, 480, 65031, 65357] 86337 .leaf .leaf) .leaf) (.node [56, 146, 288, 448, 65101, 65319] 86337 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65117] 90433 (.node [56, 146, 292, 448, 65031, 65101] 86337 (.node [56, 146, 292, 448, 65031, 65097] 86323 (.node [56, 146, 288, 480, 65031, 65101] 90433 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65113] 86323 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65357] 86337 (.node [56, 146, 292, 448, 65031, 65245] 90433 (.node [56, 146, 292, 448, 65031, 65241] 86323 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65485] 86337 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRLLR_ok : bank4LRLLR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LRLL : Cache := .node [56, 146, 190, 484, 65031, 65481] 86323 bank4LRLLL bank4LRLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRLL_ok : bank4LRLL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LRLLL_ok bank4LRLLR_ok
def bank4LRLRL : Cache := (.node [56, 146, 292, 482, 65031, 65097] 0 (.node [56, 146, 292, 466, 65097, 65159] 86339 (.node [56, 146, 292, 450, 65031, 65101] 91443 (.node [56, 146, 292, 450, 65031, 65097] 86339 (.node [56, 146, 292, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 292, 450, 65097, 65175] 86339 .leaf .leaf)) (.node [56, 146, 292, 480, 65031, 65113] 90433 (.node [56, 146, 292, 480, 65031, 65101] 90433 (.node [56, 146, 292, 480, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 480, 65097, 65159] 86339 .leaf .leaf))) (.node [56, 146, 294, 448, 65101, 65175] 86339 (.node [56, 146, 294, 448, 65031, 65485] 86339 (.node [56, 146, 294, 448, 65029, 65101] 86339 (.node [56, 146, 292, 482, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 146, 294, 448, 65087, 65101] 86339 .leaf .leaf)) (.node [56, 146, 316, 448, 65101, 65319] 86337 (.node [56, 146, 308, 480, 65031, 65097] 86339 (.node [56, 146, 294, 448, 65101, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 316, 480, 65031, 65097] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRLRL_ok : bank4LRLRL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LRLRR : Cache := (.node [56, 146, 448, 502, 65101, 65319] 86339 (.node [56, 146, 448, 484, 65031, 65101] 86337 (.node [56, 146, 448, 480, 65031, 65101] 86337 (.node [56, 146, 448, 466, 65101, 65319] 86337 (.node [56, 146, 438, 448, 65101, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 480, 65101, 65319] 86337 .leaf .leaf)) (.node [56, 146, 448, 484, 65101, 65319] 86337 (.node [56, 146, 448, 484, 65063, 65101] 86337 (.node [56, 146, 448, 484, 65031, 65117] 91443 .leaf .leaf) .leaf) (.node [56, 146, 448, 486, 65031, 65101] 86339 .leaf .leaf))) (.node [56, 146, 448, 65027, 65101, 65319] 86337 (.node [56, 146, 448, 506, 65101, 65319] 91441 (.node [56, 146, 448, 504, 65101, 65319] 86337 (.node [56, 146, 448, 504, 65063, 65101] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 508, 65101, 65319] 86337 .leaf .leaf)) (.node [56, 146, 448, 65029, 65243, 65319] 86321 (.node [56, 146, 448, 65029, 65101, 65511] 86337 (.node [56, 146, 448, 65029, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65029, 65247, 65319] 86321 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRLRR_ok : bank4LRLRR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LRLR : Cache := .node [56, 146, 316, 482, 65031, 65097] 0 bank4LRLRL bank4LRLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRLR_ok : bank4LRLR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LRLRL_ok bank4LRLRR_ok
def bank4LRL : Cache := .node [56, 146, 292, 448, 65101, 65287] 86337 bank4LRLL bank4LRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRL_ok : bank4LRL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LRLL_ok bank4LRLR_ok
def bank4LRRLL : Cache := (.node [56, 146, 448, 65087, 65101, 65319] 86337 (.node [56, 146, 448, 65031, 65319, 65485] 86337 (.node [56, 146, 448, 65031, 65101, 65319] 86337 (.node [56, 146, 448, 65031, 65063, 65101] 86337 (.node [56, 146, 448, 65029, 65319, 65485] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65031, 65101, 65511] 86337 .leaf .leaf)) (.node [56, 146, 448, 65063, 65101] 86337 (.node [56, 146, 448, 65031, 65485, 65511] 86337 (.node [56, 146, 448, 65031, 65357, 65511] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65085, 65101, 65319] 86337 .leaf .leaf))) (.node [56, 146, 448, 65101, 65103, 65319] 86337 (.node [56, 146, 448, 65093, 65101, 65319] 86337 (.node [56, 146, 448, 65087, 65319, 65357] 86337 (.node [56, 146, 448, 65087, 65101, 65511] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65097, 65101, 65319] 86337 .leaf .leaf)) (.node [56, 146, 448, 65101, 65175, 65319] 86337 (.node [56, 146, 448, 65101, 65149, 65319] 86337 (.node [56, 146, 448, 65101, 65133, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65175, 65511] 86337 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRRLL_ok : bank4LRRLL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LRRLR : Cache := (.node [56, 146, 448, 65101, 65319, 65471] 86337 (.node [56, 146, 448, 65101, 65319] 86337 (.node [56, 146, 448, 65101, 65285, 65319] 86337 (.node [56, 146, 448, 65101, 65279, 65319] 86337 (.node [56, 146, 448, 65101, 65275, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65287, 65319] 86337 .leaf .leaf)) (.node [56, 146, 448, 65101, 65319, 65391] 86337 (.node [56, 146, 448, 65101, 65319, 65389] 86337 (.node [56, 146, 448, 65101, 65319, 65343] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65319, 65463] 86337 .leaf .leaf))) (.node [56, 146, 448, 65101, 65319, 65495] 86337 (.node [56, 146, 448, 65101, 65319, 65485] 86337 (.node [56, 146, 448, 65101, 65319, 65479] 86337 (.node [56, 146, 448, 65101, 65319, 65477] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65319, 65487] 86337 .leaf .leaf)) (.node [56, 146, 448, 65101, 65319, 65511] 86337 (.node [56, 146, 448, 65101, 65319, 65503] 86337 (.node [56, 146, 448, 65101, 65319, 65499] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65319, 65517] 86337 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRRLR_ok : bank4LRRLR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LRRL : Cache := .node [56, 146, 448, 65101, 65247, 65319] 86337 bank4LRRLL bank4LRRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRRL_ok : bank4LRRL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LRRLL_ok bank4LRRLR_ok
def bank4LRRRL : Cache := (.node [56, 146, 450, 486, 65031, 65101] 91443 (.node [56, 146, 448, 65149, 65247, 65319] 90433 (.node [56, 146, 448, 65101, 65343, 65511] 86337 (.node [56, 146, 448, 65101, 65319, 65533] 86337 (.node [56, 146, 448, 65101, 65319, 65527] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65463, 65511] 86337 .leaf .leaf)) (.node [56, 146, 448, 65247, 65319, 65485] 86337 (.node [56, 146, 448, 65175, 65319, 65357] 86337 (.node [56, 146, 448, 65149, 65319, 65485] 86337 .leaf .leaf) .leaf) (.node [56, 146, 450, 484, 65031, 65101] 91443 .leaf .leaf))) (.node [56, 146, 466, 65101, 65319, 65479] 91441 (.node [56, 146, 466, 484, 65101, 65319] 91443 (.node [56, 146, 464, 484, 65031, 65101] 90435 (.node [56, 146, 452, 504, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 466, 65031, 65101, 65511] 91441 .leaf .leaf)) (.node [56, 146, 480, 484, 65031, 65097] 86339 (.node [56, 146, 466, 65101, 65319, 65511] 91441 (.node [56, 146, 466, 65101, 65319, 65485] 91441 .leaf .leaf) .leaf) (.node [56, 146, 480, 484, 65031, 65101] 0 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRRRL_ok : bank4LRRRL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LRRRR : Cache := (.node [56, 146, 480, 65031, 65357, 65479] 0 (.node [56, 146, 480, 65031, 65097, 65405] 86339 (.node [56, 146, 480, 65031, 65097, 65101] 86339 (.node [56, 146, 480, 508, 65031, 65097] 86339 (.node [56, 146, 480, 504, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 146, 480, 65031, 65097, 65357] 86339 .leaf .leaf)) (.node [56, 146, 480, 65031, 65101, 65511] 0 (.node [56, 146, 480, 65031, 65101, 65479] 0 (.node [56, 146, 480, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 146, 480, 65031, 65357] 0 .leaf .leaf))) (.node [56, 146, 484, 504, 65031, 65101] 86339 (.node [56, 146, 484, 498, 65031, 65097] 86339 (.node [56, 146, 480, 65101, 65319] 0 (.node [56, 146, 480, 65097, 65101, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 484, 504, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 484, 506, 65031, 65097] 86339 (.node [56, 146, 484, 504, 65101, 65319] 90435 (.node [56, 146, 484, 504, 65031, 65485] 86339 .leaf .leaf) .leaf) (.node [56, 146, 484, 506, 65031, 65101] 0 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRRRR_ok : bank4LRRRR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LRRR : Cache := .node [56, 146, 480, 498, 65031, 65101] 0 bank4LRRRL bank4LRRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRRR_ok : bank4LRRR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LRRRL_ok bank4LRRRR_ok
def bank4LRR : Cache := .node [56, 146, 448, 65101, 65319, 65519] 86337 bank4LRRL bank4LRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRR_ok : bank4LRR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LRRL_ok bank4LRRR_ok
def bank4LR : Cache := .node [56, 146, 448, 65029, 65319, 65357] 86337 bank4LRL bank4LRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LR_ok : bank4LR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LRL_ok bank4LRR_ok
def bank4L : Cache := .node [56, 128, 292, 466, 65031, 65101] 86337 bank4LL bank4LR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4L_ok : bank4L.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LL_ok bank4LR_ok
def bank4RLLLL : Cache := (.node [56, 162, 292, 466, 65031, 65097] 90433 (.node [56, 150, 450, 484, 65031, 65097] 86339 (.node [56, 146, 504, 65101, 65319, 65511] 0 (.node [56, 146, 504, 65101, 65319, 65479] 91441 (.node [56, 146, 504, 65031, 65357, 65511] 0 .leaf .leaf) .leaf) (.node [56, 150, 292, 450, 65031, 65097] 86339 (.node [56, 150, 186, 484, 65031, 65481] 86339 .leaf .leaf) .leaf)) (.node [56, 150, 484, 506, 65031, 65097] 86339 (.node [56, 150, 466, 484, 65097, 65319] 86339 (.node [56, 150, 466, 484, 65031, 65101] 86339 .leaf .leaf) .leaf) (.node [56, 162, 292, 448, 65097, 65175] 0 .leaf .leaf))) (.node [56, 186, 292, 448, 65031, 65497] 86323 (.node [56, 178, 448, 484, 65031, 65113] 86339 (.node [56, 178, 292, 450, 65097, 65175] 86339 (.node [56, 178, 292, 448, 65031, 65497] 86339 .leaf .leaf) .leaf) (.node [56, 186, 292, 448, 65031, 65113] 86323 .leaf .leaf)) (.node [56, 186, 292, 482, 65097, 65175] 0 (.node [56, 186, 292, 466, 65097, 65159] 86339 (.node [56, 186, 292, 450, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 186, 448, 466, 65101, 65319] 91457 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLLLL_ok : bank4RLLLL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RLLLR : Cache := (.node [56, 288, 292, 450, 65097, 65175] 0 (.node [56, 256, 292, 450, 65097, 65175] 86323 (.node [56, 186, 466, 484, 65031, 65101] 0 (.node [56, 186, 448, 65101, 65247, 65319] 90417 (.node [56, 186, 448, 65101, 65243, 65319] 90417 .leaf .leaf) .leaf) (.node [56, 190, 466, 484, 65031, 65097] 86323 .leaf .leaf)) (.node [56, 258, 448, 466, 65101, 65319] 86337 (.node [56, 256, 466, 484, 65031, 65101] 86337 (.node [56, 256, 448, 466, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 260, 466, 65031, 65097, 65511] 86337 .leaf .leaf))) (.node [56, 292, 448, 450, 65097, 65175] 86323 (.node [56, 292, 438, 450, 65097, 65175] 86339 (.node [56, 292, 316, 450, 65097, 65175] 0 (.node [56, 288, 448, 466, 65031, 65101] 86337 .leaf .leaf) .leaf) (.node [56, 292, 448, 450, 65031, 65113] 86323 .leaf .leaf)) (.node [56, 292, 448, 482, 65097, 65175] 0 (.node [56, 292, 448, 466, 65101, 65319] 86337 (.node [56, 292, 448, 466, 65031, 65101] 86337 .leaf .leaf) .leaf) (.node [56, 292, 448, 498, 65031, 65113] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLLLR_ok : bank4RLLLR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RLLL : Cache := .node [56, 186, 448, 484, 65031, 65113] 86323 bank4RLLLL bank4RLLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLLL_ok : bank4RLLL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RLLLL_ok bank4RLLLR_ok
def bank4RLLRL : Cache := (.node [56, 292, 450, 504, 65047, 65097] 86339 (.node [56, 292, 450, 486, 65047, 65097] 86339 (.node [56, 292, 450, 482, 65097, 65175] 0 (.node [56, 292, 450, 466, 65097, 65175] 86339 (.node [56, 292, 450, 466, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 486, 65031, 65113] 0 .leaf .leaf)) (.node [56, 292, 450, 504, 65031, 65113] 0 (.node [56, 292, 450, 502, 65097, 65175] 86339 (.node [56, 292, 450, 486, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 504, 65031, 65241] 0 .leaf .leaf))) (.node [56, 292, 450, 508, 65097, 65175] 91443 (.node [56, 292, 450, 506, 65047, 65097] 86339 (.node [56, 292, 450, 506, 65031, 65113] 0 (.node [56, 292, 450, 504, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 506, 65097, 65175] 86339 .leaf .leaf)) (.node [56, 292, 450, 65031, 65047, 65097] 86339 (.node [56, 292, 450, 65025, 65097, 65175] 86323 (.node [56, 292, 450, 510, 65097, 65175] 86323 .leaf .leaf) .leaf) (.node [56, 292, 450, 65031, 65097, 65113] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLLRL_ok : bank4RLLRL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RLLRR : Cache := (.node [56, 292, 450, 65097, 65145, 65175] 86339 (.node [56, 292, 450, 65031, 65241] 0 (.node [56, 292, 450, 65031, 65097, 65495] 86339 (.node [56, 292, 450, 65031, 65097, 65247] 86339 (.node [56, 292, 450, 65031, 65097, 65241] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65031, 65113] 0 .leaf .leaf)) (.node [56, 292, 450, 65097, 65103, 65175] 86339 (.node [56, 292, 450, 65087, 65097, 65175] 86323 (.node [56, 292, 450, 65047, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65129, 65175] 0 .leaf .leaf))) (.node [56, 292, 450, 65097, 65175, 65247] 86339 (.node [56, 292, 450, 65097, 65175, 65215] 86323 (.node [56, 292, 450, 65097, 65175, 65207] 86339 (.node [56, 292, 450, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175, 65243] 86339 .leaf .leaf)) (.node [56, 292, 450, 65097, 65175, 65405] 91443 (.node [56, 292, 450, 65097, 65175, 65389] 86339 (.node [56, 292, 450, 65097, 65175, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175, 65463] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLLRR_ok : bank4RLLRR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RLLR : Cache := .node [56, 292, 450, 65031, 65097, 65175] 86339 bank4RLLRL bank4RLLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLLR_ok : bank4RLLR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RLLRL_ok bank4RLLRR_ok
def bank4RLL : Cache := .node [56, 292, 448, 506, 65031, 65113] 86323 bank4RLLL bank4RLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLL_ok : bank4RLL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RLLL_ok bank4RLLR_ok
def bank4RLRLL : Cache := (.node [56, 292, 466, 482, 65031, 65097] 0 (.node [56, 292, 450, 65097, 65175, 65511] 86339 (.node [56, 292, 450, 65097, 65175, 65495] 86339 (.node [56, 292, 450, 65097, 65175, 65483] 86339 (.node [56, 292, 450, 65097, 65175, 65479] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175, 65499] 86339 .leaf .leaf)) (.node [56, 292, 450, 65097, 65175, 65529] 86339 (.node [56, 292, 450, 65097, 65175, 65527] 86339 (.node [56, 292, 450, 65097, 65175, 65519] 86323 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175, 65531] 86339 .leaf .leaf))) (.node [56, 292, 466, 65031, 65097, 65479] 86339 (.node [56, 292, 466, 486, 65097, 65175] 86339 (.node [56, 292, 466, 486, 65031, 65097] 86339 (.node [56, 292, 466, 484, 65101, 65319] 90433 .leaf .leaf) .leaf) (.node [56, 292, 466, 65031, 65097, 65159] 86339 .leaf .leaf)) (.node [56, 292, 466, 65031, 65101, 65517] 86339 (.node [56, 292, 466, 65031, 65101, 65511] 0 (.node [56, 292, 466, 65031, 65097, 65511] 86339 .leaf .leaf) .leaf) (.node [56, 292, 466, 65031, 65113, 65511] 0 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLRLL_ok : bank4RLRLL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RLRLR : Cache := (.node [56, 292, 480, 482, 65097, 65175] 0 (.node [56, 292, 466, 65097, 65175, 65483] 86339 (.node [56, 292, 466, 65097, 65159, 65319] 86339 (.node [56, 292, 466, 65097, 65159, 65175] 86339 (.node [56, 292, 466, 65097, 65159] 86339 .leaf .leaf) .leaf) (.node [56, 292, 466, 65097, 65159, 65511] 86339 .leaf .leaf)) (.node [56, 292, 466, 65101, 65319, 65479] 91457 (.node [56, 292, 466, 65097, 65215, 65479] 86323 (.node [56, 292, 466, 65097, 65175, 65519] 86323 .leaf .leaf) .leaf) (.node [56, 292, 466, 65101, 65319, 65511] 91457 .leaf .leaf))) (.node [56, 292, 498, 65097, 65175, 65479] 86339 (.node [56, 292, 486, 506, 65097, 65175] 0 (.node [56, 292, 482, 65097, 65175] 0 (.node [56, 292, 480, 498, 65031, 65113] 90433 .leaf .leaf) .leaf) (.node [56, 292, 486, 65097, 65175, 65483] 86339 .leaf .leaf)) (.node [56, 292, 506, 65031, 65241, 65479] 0 (.node [56, 292, 506, 65031, 65113, 65479] 0 (.node [56, 292, 498, 65097, 65175, 65511] 0 .leaf .leaf) .leaf) (.node [56, 292, 506, 65047, 65097, 65479] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLRLR_ok : bank4RLRLR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RLRL : Cache := .node [56, 292, 466, 65047, 65097, 65511] 86339 bank4RLRLL bank4RLRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLRL_ok : bank4RLRL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RLRLL_ok bank4RLRLR_ok
def bank4RLRRL : Cache := (.node [56, 448, 466, 484, 65101, 65319] 86337 (.node [56, 316, 466, 484, 65031, 65101] 86339 (.node [56, 308, 466, 65031, 65097, 65511] 86339 (.node [56, 294, 448, 466, 65031, 65101] 86339 (.node [56, 292, 506, 65097, 65175, 65511] 0 .leaf .leaf) .leaf) (.node [56, 316, 450, 486, 65097, 65175] 0 .leaf .leaf)) (.node [56, 438, 466, 484, 65031, 65101] 86339 (.node [56, 316, 466, 65097, 65175, 65511] 0 (.node [56, 316, 466, 486, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 448, 466, 484, 65031, 65101] 86337 .leaf .leaf))) (.node [56, 448, 466, 65031, 65101, 65511] 86337 (.node [56, 448, 466, 65029, 65101, 65319] 86337 (.node [56, 448, 466, 506, 65101, 65319] 91457 (.node [56, 448, 466, 504, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 448, 466, 65031, 65101, 65319] 86337 .leaf .leaf)) (.node [56, 448, 466, 65101, 65243, 65319] 86337 (.node [56, 448, 466, 65101, 65149, 65319] 86337 (.node [56, 448, 466, 65031, 65319, 65357] 86337 .leaf .leaf) .leaf) (.node [56, 448, 466, 65101, 65247, 65319] 86337 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLRRL_ok : bank4RLRRL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RLRRR : Cache := (.node [56, 466, 470, 484, 65031, 65101] 86339 (.node [56, 448, 466, 65101, 65319, 65485] 86337 (.node [56, 448, 466, 65101, 65319, 65463] 86337 (.node [56, 448, 466, 65101, 65319, 65391] 86337 (.node [56, 448, 466, 65101, 65319, 65343] 86337 .leaf .leaf) .leaf) (.node [56, 448, 466, 65101, 65319, 65479] 86337 .leaf .leaf)) (.node [56, 448, 466, 65101, 65319, 65527] 86337 (.node [56, 448, 466, 65101, 65319, 65511] 86337 (.node [56, 448, 466, 65101, 65319, 65503] 86337 .leaf .leaf) .leaf) (.node [56, 450, 486, 65097, 65175, 65389] 86339 .leaf .leaf))) (.node [56, 466, 484, 65029, 65031, 65101] 86339 (.node [56, 466, 484, 508, 65031, 65101] 86339 (.node [56, 466, 484, 506, 65031, 65101] 0 (.node [56, 466, 484, 502, 65031, 65101] 86339 .leaf .leaf) .leaf) (.node [56, 466, 484, 510, 65031, 65097] 86323 .leaf .leaf)) (.node [56, 466, 484, 65031, 65101, 65149] 86339 (.node [56, 466, 484, 65031, 65101, 65103] 86339 (.node [56, 466, 484, 65031, 65087, 65101] 86337 .leaf .leaf) .leaf) (.node [56, 466, 484, 65031, 65101, 65175] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLRRR_ok : bank4RLRRR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RLRR : Cache := .node [56, 448, 466, 65101, 65319] 86337 bank4RLRRL bank4RLRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLRR_ok : bank4RLRR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RLRRL_ok bank4RLRRR_ok
def bank4RLR : Cache := .node [56, 292, 506, 65097, 65175, 65479] 86339 bank4RLRL bank4RLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLR_ok : bank4RLR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RLRL_ok bank4RLRR_ok
def bank4RL : Cache := .node [56, 292, 450, 65097, 65175, 65471] 86323 bank4RLL bank4RLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RL_ok : bank4RL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RLL_ok bank4RLR_ok
def bank4RRLLL : Cache := (.node [56, 466, 65031, 65101, 65319, 65511] 0 (.node [56, 466, 484, 65031, 65101, 65517] 86339 (.node [56, 466, 484, 65031, 65101, 65495] 86339 (.node [56, 466, 484, 65031, 65101, 65389] 86339 (.node [56, 466, 484, 65031, 65101, 65319] 0 .leaf .leaf) .leaf) (.node [56, 466, 484, 65031, 65101, 65511] 0 (.node [56, 466, 484, 65031, 65101, 65503] 86339 .leaf .leaf) .leaf)) (.node [56, 466, 65031, 65097, 65101, 65511] 86339 (.node [56, 466, 484, 65101, 65319] 91459 (.node [56, 466, 484, 65097, 65101, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 466, 65031, 65101, 65319, 65479] 91457 .leaf .leaf))) (.node [56, 466, 65101, 65319, 65485] 91457 (.node [56, 466, 65097, 65175, 65389, 65511] 86339 (.node [56, 466, 65031, 65319, 65357, 65479] 91457 (.node [56, 466, 65031, 65101, 65511] 0 .leaf .leaf) .leaf) (.node [56, 466, 65101, 65319, 65479] 91457 .leaf .leaf)) (.node [56, 484, 498, 65031, 65097, 65175] 86339 (.node [56, 470, 484, 506, 65031, 65097] 86339 (.node [56, 466, 65101, 65319, 65511] 91457 .leaf .leaf) .leaf) (.node [58, 146, 316, 480, 65031, 65097] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRLLL_ok : bank4RRLLL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RRLLR : Cache := (.node [60, 146, 484, 504, 65031, 65101] 86339 (.node [60, 146, 480, 498, 65031, 65097] 86339 (.node [60, 146, 448, 504, 65101, 65319] 86337 (.node [60, 146, 186, 484, 65031, 65481] 86339 (.node [60, 146, 186, 448, 65101, 65319] 91441 .leaf .leaf) .leaf) (.node [60, 146, 480, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [60, 146, 480, 65031, 65097, 65479] 86339 (.node [60, 146, 480, 65031, 65097] 86339 (.node [60, 146, 480, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [60, 146, 480, 65031, 65097, 65511] 86339 .leaf .leaf))) (.node [64, 146, 316, 480, 65031, 65097] 86337 (.node [60, 186, 466, 484, 65031, 65097] 86339 (.node [60, 146, 504, 65031, 65097, 65511] 86339 (.node [60, 146, 484, 506, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [60, 466, 484, 506, 65031, 65097] 86339 .leaf .leaf)) (.node [128, 186, 292, 448, 65031, 65113] 86323 (.node [128, 146, 316, 480, 65031, 65097] 86337 (.node [64, 186, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [130, 146, 316, 480, 65031, 65097] 0 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRLLR_ok : bank4RRLLR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RRLL : Cache := .node [58, 292, 448, 65031, 65113] 86323 bank4RRLLL bank4RRLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRLL_ok : bank4RRLL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RRLLL_ok bank4RRLLR_ok
def bank4RRLRL : Cache := (.node [146, 288, 312, 448, 65031, 65101] 86337 (.node [146, 186, 448, 484, 65031, 65113] 86323 (.node [146, 186, 316, 480, 65031, 65097] 86339 (.node [146, 186, 292, 448, 65031, 65113] 86323 (.node [146, 162, 316, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [146, 186, 316, 482, 65031, 65097] 0 .leaf .leaf)) (.node [146, 260, 316, 480, 65031, 65097] 86337 (.node [146, 186, 448, 65101, 65149, 65319] 91441 (.node [146, 186, 448, 65101, 65145, 65319] 90435 .leaf .leaf) .leaf) (.node [146, 260, 504, 65087, 65097, 65511] 86337 .leaf .leaf))) (.node [146, 292, 312, 450, 65031, 65097] 86339 (.node [146, 288, 316, 480, 65031, 65097] 86339 (.node [146, 288, 316, 450, 65031, 65097] 0 (.node [146, 288, 316, 448, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [146, 288, 316, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [146, 292, 504, 65087, 65113, 65479] 86323 (.node [146, 292, 504, 65087, 65101, 65479] 86337 (.node [146, 292, 316, 480, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [146, 292, 504, 65087, 65241, 65479] 86323 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRLRL_ok : bank4RRLRL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RRLRR : Cache := (.node [146, 316, 480, 484, 65031, 65097] 86339 (.node [146, 316, 448, 480, 65031, 65097] 86337 (.node [146, 316, 438, 480, 65031, 65097] 86339 (.node [146, 316, 318, 480, 65031, 65097] 86339 (.node [146, 304, 316, 480, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [146, 316, 446, 480, 65031, 65097] 86339 .leaf .leaf)) (.node [146, 316, 450, 482, 65031, 65097] 0 (.node [146, 316, 448, 504, 65101, 65319] 86337 (.node [146, 316, 448, 482, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [146, 316, 480, 482, 65031, 65097] 0 .leaf .leaf))) (.node [146, 316, 480, 508, 65031, 65097] 86339 (.node [146, 316, 480, 504, 65031, 65097] 86339 (.node [146, 316, 480, 502, 65031, 65097] 86339 (.node [146, 316, 480, 498, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [146, 316, 480, 506, 65031, 65097] 86339 .leaf .leaf)) (.node [146, 316, 480, 65031, 65087, 65097] 86337 (.node [146, 316, 480, 65025, 65031, 65097] 86339 (.node [146, 316, 480, 510, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65089, 65097] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRLRR_ok : bank4RRLRR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RRLR : Cache := .node [146, 292, 504, 65087, 65357, 65479] 86337 bank4RRLRL bank4RRLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRLR_ok : bank4RRLR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RRLRL_ok bank4RRLRR_ok
def bank4RRL : Cache := .node [144, 292, 506, 65087, 65097, 65479] 86323 bank4RRLL bank4RRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRL_ok : bank4RRL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RRLL_ok bank4RRLR_ok
def bank4RRRLL : Cache := (.node [146, 316, 480, 65031, 65097, 65405] 86339 (.node [146, 316, 480, 65031, 65097, 65243] 86339 (.node [146, 316, 480, 65031, 65097, 65145] 86339 (.node [146, 316, 480, 65031, 65097, 65103] 86339 (.node [146, 316, 480, 65031, 65097, 65099] 0 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [146, 316, 480, 65031, 65097, 65343] 86337 (.node [146, 316, 480, 65031, 65097, 65319] 86339 (.node [146, 316, 480, 65031, 65097, 65247] 90433 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65097, 65389] 86339 .leaf .leaf))) (.node [146, 316, 480, 65031, 65097, 65511] 86339 (.node [146, 316, 480, 65031, 65097, 65487] 86339 (.node [146, 316, 480, 65031, 65097, 65479] 86339 (.node [146, 316, 480, 65031, 65097, 65471] 86337 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65097, 65495] 90433 .leaf .leaf)) (.node [146, 316, 480, 65031, 65097, 65519] 86339 (.node [146, 316, 480, 65031, 65097, 65517] 86339 (.node [146, 316, 480, 65031, 65097, 65513] 86339 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65097, 65527] 86337 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRRLL_ok : bank4RRRLL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RRRLR : Cache := (.node [146, 316, 486, 506, 65031, 65097] 0 (.node [146, 316, 482, 65031, 65097] 0 (.node [146, 316, 480, 65097, 65175, 65479] 0 (.node [146, 316, 480, 65097, 65103, 65175] 0 (.node [146, 316, 480, 65087, 65097, 65479] 86337 .leaf .leaf) .leaf) (.node [146, 316, 480, 65097, 65175, 65511] 0 .leaf .leaf)) (.node [146, 316, 484, 65031, 65097, 65513] 86339 (.node [146, 316, 484, 504, 65031, 65101] 86339 (.node [146, 316, 484, 498, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [146, 316, 486, 504, 65031, 65097] 86339 .leaf .leaf))) (.node [146, 316, 506, 65031, 65097, 65511] 0 (.node [146, 316, 504, 65031, 65097, 65511] 86339 (.node [146, 316, 498, 65031, 65097, 65513] 86339 (.node [146, 316, 498, 65031, 65097, 65511] 0 .leaf .leaf) .leaf) (.node [146, 316, 504, 65097, 65175, 65511] 0 .leaf .leaf)) (.node [146, 452, 504, 65087, 65097, 65319] 86337 (.node [146, 448, 504, 65101, 65319, 65343] 86337 (.node [146, 448, 504, 65087, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [146, 484, 504, 65031, 65087, 65101] 86337 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRRLR_ok : bank4RRRLR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RRRL : Cache := .node [146, 316, 480, 65031, 65097, 65531] 86337 bank4RRRLL bank4RRRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRRL_ok : bank4RRRL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RRRLL_ok bank4RRRLR_ok
def bank4RRRRL : Cache := (.node [186, 292, 448, 484, 65031, 65113] 86323 (.node [186, 292, 294, 448, 65031, 65113] 0 (.node [178, 316, 448, 65097, 65175, 65319] 0 (.node [178, 292, 448, 65031, 65087, 65113] 86339 (.node [178, 292, 316, 448, 65031, 65113] 86339 .leaf .leaf) .leaf) (.node [186, 256, 292, 448, 65031, 65113] 86323 .leaf .leaf)) (.node [186, 292, 446, 448, 65031, 65113] 86323 (.node [186, 292, 438, 448, 65031, 65113] 86339 (.node [186, 292, 316, 448, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [186, 292, 448, 466, 65031, 65113] 86323 .leaf .leaf))) (.node [186, 292, 448, 65031, 65113] 86323 (.node [186, 292, 448, 65025, 65031, 65113] 86323 (.node [186, 292, 448, 506, 65031, 65113] 86323 (.node [186, 292, 448, 504, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65087, 65113] 86323 .leaf .leaf)) (.node [186, 292, 448, 65031, 65113, 65175] 86323 (.node [186, 292, 448, 65031, 65113, 65145] 86323 (.node [186, 292, 448, 65031, 65113, 65119] 86323 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65113, 65215] 86323 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRRRL_ok : bank4RRRRL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RRRRR : Cache := (.node [186, 316, 448, 65097, 65175, 65511] 0 (.node [186, 292, 448, 65031, 65113, 65497] 86323 (.node [186, 292, 448, 65031, 65113, 65405] 86323 (.node [186, 292, 448, 65031, 65113, 65319] 90417 (.node [186, 292, 448, 65031, 65113, 65275] 86323 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65113, 65479] 86323 .leaf .leaf)) (.node [186, 294, 316, 448, 65097, 65175] 0 (.node [186, 292, 504, 65031, 65113, 65479] 90417 (.node [186, 292, 448, 65031, 65113, 65511] 90417 .leaf .leaf) .leaf) (.node [186, 316, 448, 65097, 65175, 65319] 0 .leaf .leaf))) (.node [292, 316, 450, 65097, 65145, 65175] 0 (.node [292, 316, 450, 504, 65097, 65175] 0 (.node [186, 448, 484, 65031, 65113] 86323 (.node [186, 316, 466, 65031, 65097, 65511] 99651 .leaf .leaf) .leaf) (.node [292, 316, 450, 506, 65097, 65175] 0 .leaf .leaf)) (.node [316, 480, 498, 65031, 65097, 65175] 0 (.node [292, 450, 504, 65087, 65097, 65175] 86323 (.node [292, 316, 506, 65097, 65175, 65479] 0 .leaf .leaf) .leaf) (.node [316, 480, 498, 65031, 65097, 65243] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRRRR_ok : bank4RRRRR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RRRR : Cache := .node [186, 292, 448, 65031, 65113, 65243] 86323 bank4RRRRL bank4RRRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRRR_ok : bank4RRRR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RRRRL_ok bank4RRRRR_ok
def bank4RRR : Cache := .node [178, 186, 292, 448, 65031, 65113] 86339 bank4RRRL bank4RRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRR_ok : bank4RRR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RRRL_ok bank4RRRR_ok
def bank4RR : Cache := .node [146, 316, 480, 65031, 65097] 86339 bank4RRL bank4RRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RR_ok : bank4RR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RRL_ok bank4RRR_ok
def bank4R : Cache := .node [56, 466, 484, 65031, 65101, 65247] 86339 bank4RL bank4RR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4R_ok : bank4R.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RL_ok bank4RR_ok
def bank4 : Cache := .node [56, 146, 504, 65031, 65101, 65511] 0 bank4L bank4R
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4_ok : bank4.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4L_ok bank4R_ok
theorem safe4 : knownSafe T 4 bank4 := safe_layer T ps (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ safe3 bank4_ok
def bank5LLLLLL : Cache := (.node [2, 16, 56, 292, 448, 65031, 65097] 86323 (.node [2, 4, 56, 448, 466, 65097, 65319] 86337 (.node [2, 4, 56, 146, 484, 65031, 65481] 91443 (.node [2, 4, 56, 146, 448, 65101, 65319] 86337 (.node [2, 4, 56, 146, 448, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [2, 4, 56, 292, 448, 65097, 65175] 86339 .leaf .leaf)) (.node [2, 4, 56, 466, 484, 65031, 65097] 95555 (.node [2, 4, 56, 448, 65097, 65243, 65319] 86337 (.node [2, 4, 56, 448, 484, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [2, 8, 56, 292, 448, 65097, 65175] 86339 .leaf .leaf))) (.node [2, 56, 58, 292, 448, 65097, 65175] 86339 (.node [2, 32, 56, 292, 448, 65097, 65175] 0 (.node [2, 16, 56, 292, 450, 65031, 65097] 91443 (.node [2, 16, 56, 292, 448, 65097, 65175] 86323 .leaf .leaf) .leaf) (.node [2, 32, 146, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [2, 56, 128, 292, 448, 65097, 65175] 86323 (.node [2, 56, 64, 292, 448, 65097, 65175] 86323 .leaf .leaf) (.node [2, 56, 128, 292, 466, 65097, 65175] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLLLLL_ok : bank5LLLLLL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LLLLLR : Cache := (.node [2, 56, 146, 448, 484, 65031, 65101] 91443 (.node [2, 56, 146, 292, 450, 65031, 65097] 86339 (.node [2, 56, 146, 292, 448, 65031, 65113] 91443 (.node [2, 56, 146, 292, 448, 65031, 65101] 91443 (.node [2, 56, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [2, 56, 146, 292, 448, 65097, 65175] 86339 .leaf .leaf)) (.node [2, 56, 146, 292, 480, 65097, 65175] 0 (.node [2, 56, 146, 292, 480, 65031, 65097] 0 (.node [2, 56, 146, 292, 450, 65097, 65175] 91443 .leaf .leaf) .leaf) (.node [2, 56, 146, 316, 480, 65031, 65097] 0 .leaf .leaf))) (.node [2, 56, 178, 292, 448, 65097, 65175] 86339 (.node [2, 56, 150, 292, 448, 65031, 65097] 86339 (.node [2, 56, 146, 448, 65101, 65319] 91441 (.node [2, 56, 146, 448, 65097, 65101, 65319] 86339 .leaf .leaf) .leaf) (.node [2, 56, 150, 448, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [2, 56, 292, 294, 448, 65097, 65175] 86339 (.node [2, 56, 256, 292, 448, 65097, 65175] 86323 .leaf .leaf) (.node [2, 56, 292, 316, 448, 65097, 65175] 0 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLLLLR_ok : bank5LLLLLR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LLLLL : Cache := .node [2, 56, 144, 292, 450, 65031, 65097] 91443 bank5LLLLLL bank5LLLLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLLLL_ok : bank5LLLLL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LLLLLL_ok bank5LLLLLR_ok
def bank5LLLLR : Cache := (.node [2, 56, 292, 448, 65097, 65175, 65481] 86339 (.node [2, 56, 292, 448, 65097, 65145, 65175] 86339 (.node [2, 56, 292, 448, 65025, 65097, 65175] 86323 (.node [2, 56, 292, 448, 504, 65097, 65175] 86339 (.node [2, 56, 292, 448, 502, 65097, 65175] 86339 (.node [2, 56, 292, 448, 484, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [2, 56, 292, 448, 506, 65097, 65175] 86339 .leaf .leaf)) (.node [2, 56, 292, 448, 65031, 65113] 0 (.node [2, 56, 292, 448, 65031, 65097, 65495] 86339 (.node [2, 56, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [2, 56, 292, 448, 65097, 65099, 65175] 86339 .leaf .leaf))) (.node [2, 56, 292, 448, 65097, 65175, 65389] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65247] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65215] 86323 (.node [2, 56, 292, 448, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [2, 56, 292, 448, 65097, 65175, 65319] 86339 .leaf .leaf)) (.node [2, 56, 292, 448, 65097, 65175, 65463] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65391] 86323 .leaf .leaf) (.node [2, 56, 292, 448, 65097, 65175, 65479] 86339 .leaf .leaf)))) (.node [2, 56, 292, 450, 65031, 65097, 65243] 86339 (.node [2, 56, 292, 450, 466, 65097, 65175] 95555 (.node [2, 56, 292, 448, 65097, 65175, 65511] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65499] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65495] 86339 .leaf .leaf) .leaf) (.node [2, 56, 292, 450, 466, 65031, 65097] 86339 .leaf .leaf)) (.node [2, 56, 292, 450, 504, 65097, 65175] 95555 (.node [2, 56, 292, 450, 486, 65097, 65175] 95555 .leaf .leaf) (.node [2, 56, 292, 450, 65031, 65097, 65175] 95555 .leaf .leaf))) (.node [2, 56, 292, 466, 65031, 65097, 65511] 86339 (.node [2, 56, 292, 466, 486, 65031, 65097] 86339 (.node [2, 56, 292, 466, 484, 65097, 65175] 95555 (.node [2, 56, 292, 450, 65097, 65175] 95555 .leaf .leaf) .leaf) (.node [2, 56, 292, 466, 65031, 65097, 65479] 86339 .leaf .leaf)) (.node [2, 56, 292, 480, 65097, 65175] 0 (.node [2, 56, 292, 466, 65097, 65175, 65481] 86339 .leaf .leaf) (.node [2, 56, 292, 504, 65097, 65175, 65479] 95555 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLLLR_ok : bank5LLLLR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LLLL : Cache := .node [2, 56, 292, 448, 450, 65097, 65175] 86339 bank5LLLLL bank5LLLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLLL_ok : bank5LLLL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LLLLL_ok bank5LLLLR_ok
def bank5LLLRL : Cache := (.node [4, 32, 56, 146, 448, 65031, 65101] 86337 (.node [4, 16, 56, 186, 448, 65097, 65319] 90417 (.node [4, 8, 56, 448, 466, 65097, 65319] 86337 (.node [4, 8, 56, 146, 448, 65101, 65319] 86337 (.node [4, 8, 56, 146, 448, 65097, 65319] 86337 (.node [2, 146, 316, 480, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 8, 56, 146, 484, 65031, 65481] 86337 .leaf .leaf)) (.node [4, 16, 56, 146, 448, 65101, 65319] 91441 (.node [4, 16, 56, 146, 448, 65097, 65319] 91441 (.node [4, 8, 56, 466, 484, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [4, 16, 56, 146, 484, 65031, 65481] 90401 .leaf .leaf))) (.node [4, 16, 186, 448, 484, 65031, 65097] 90417 (.node [4, 16, 146, 186, 448, 65097, 65319] 91441 (.node [4, 16, 56, 466, 484, 65031, 65097] 0 (.node [4, 16, 56, 448, 466, 65097, 65319] 91441 .leaf .leaf) .leaf) (.node [4, 16, 186, 292, 448, 65031, 65097] 90417 .leaf .leaf)) (.node [4, 24, 56, 146, 448, 65097, 65319] 91441 (.node [4, 16, 186, 448, 65097, 65319] 90417 .leaf .leaf) (.node [4, 32, 56, 146, 448, 65031, 65097] 86337 .leaf .leaf)))) (.node [4, 32, 56, 448, 466, 65097, 65319] 86337 (.node [4, 32, 56, 146, 480, 65031, 65097] 90433 (.node [4, 32, 56, 146, 448, 65097, 65319] 86337 (.node [4, 32, 56, 146, 448, 65063, 65097] 86337 (.node [4, 32, 56, 146, 448, 65031, 65481] 86337 .leaf .leaf) .leaf) (.node [4, 32, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf)) (.node [4, 32, 56, 146, 484, 65031, 65481] 90401 (.node [4, 32, 56, 146, 480, 65097, 65319] 90433 .leaf .leaf) (.node [4, 32, 56, 448, 466, 65031, 65097] 86337 .leaf .leaf))) (.node [4, 34, 56, 146, 448, 65097, 65319] 0 (.node [4, 32, 60, 146, 448, 65097, 65319] 86337 (.node [4, 32, 60, 146, 448, 65031, 65097] 86337 (.node [4, 32, 56, 466, 484, 65031, 65097] 90433 .leaf .leaf) .leaf) (.node [4, 32, 146, 316, 448, 65031, 65097] 86337 .leaf .leaf)) (.node [4, 36, 56, 146, 448, 65097, 65319] 86337 (.node [4, 36, 56, 146, 448, 65031, 65097] 86337 .leaf .leaf) (.node [4, 56, 60, 146, 448, 65097, 65319] 86337 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLLRL_ok : bank5LLLRL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LLLRR : Cache := (.node [4, 56, 146, 150, 448, 65097, 65319] 86337 (.node [4, 56, 128, 146, 448, 65101, 65319] 86337 (.node [4, 56, 64, 146, 448, 65101, 65319] 86337 (.node [4, 56, 60, 466, 484, 65031, 65097] 86339 (.node [4, 56, 60, 448, 466, 65097, 65319] 86337 (.node [4, 56, 60, 146, 484, 65031, 65481] 86339 .leaf .leaf) .leaf) (.node [4, 56, 64, 146, 448, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 72, 146, 448, 65097, 65319] 86337 (.node [4, 56, 64, 466, 484, 65031, 65097] 86337 (.node [4, 56, 64, 448, 466, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 128, 146, 448, 65097, 65319] 86337 .leaf .leaf))) (.node [4, 56, 128, 466, 484, 65031, 65097] 86337 (.node [4, 56, 128, 292, 466, 65031, 65097] 86337 (.node [4, 56, 128, 146, 484, 65031, 65481] 86337 (.node [4, 56, 128, 146, 466, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 128, 448, 466, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 130, 146, 448, 65097, 65319] 86337 (.node [4, 56, 128, 466, 65097, 65319] 86337 .leaf .leaf) (.node [4, 56, 144, 146, 448, 65097, 65319] 91441 .leaf .leaf)))) (.node [4, 56, 146, 192, 448, 65097, 65319] 86337 (.node [4, 56, 146, 186, 448, 65097, 65319] 91441 (.node [4, 56, 146, 160, 448, 65031, 65097] 86337 (.node [4, 56, 146, 150, 484, 65031, 65481] 86339 (.node [4, 56, 146, 150, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 178, 448, 65097, 65319] 0 .leaf .leaf)) (.node [4, 56, 146, 186, 484, 65031, 65481] 0 (.node [4, 56, 146, 186, 448, 65101, 65319] 91441 .leaf .leaf) (.node [4, 56, 146, 190, 448, 65097, 65319] 86339 .leaf .leaf))) (.node [4, 56, 146, 256, 484, 65097, 65319] 86337 (.node [4, 56, 146, 256, 484, 65031, 65097] 86337 (.node [4, 56, 146, 256, 448, 65101, 65319] 86337 (.node [4, 56, 146, 256, 448, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 256, 484, 65031, 65481] 86337 .leaf .leaf)) (.node [4, 56, 146, 260, 448, 65097, 65319] 86337 (.node [4, 56, 146, 258, 448, 65097, 65319] 86337 .leaf .leaf) (.node [4, 56, 146, 288, 448, 65031, 65097] 86337 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLLRR_ok : bank5LLLRR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LLLR : Cache := .node [4, 56, 60, 146, 448, 65101, 65319] 86337 bank5LLLRL bank5LLLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLLR_ok : bank5LLLR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LLLRL_ok bank5LLLRR_ok
def bank5LLL : Cache := .node [2, 146, 292, 504, 65087, 65097, 65479] 86339 bank5LLLL bank5LLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLL_ok : bank5LLL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LLLL_ok bank5LLLR_ok
def bank5LLRLL : Cache := (.node [4, 56, 146, 294, 448, 65031, 65097] 86339 (.node [4, 56, 146, 292, 448, 65031, 65481] 86337 (.node [4, 56, 146, 288, 484, 65031, 65097] 90401 (.node [4, 56, 146, 288, 452, 65031, 65097] 86337 (.node [4, 56, 146, 288, 448, 65097, 65319] 86337 (.node [4, 56, 146, 288, 448, 65031, 65481] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 288, 480, 65031, 65097] 90433 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 65031, 65113] 90433 (.node [4, 56, 146, 292, 448, 65031, 65101] 86337 (.node [4, 56, 146, 292, 448, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 448, 65031, 65241] 90433 .leaf .leaf))) (.node [4, 56, 146, 292, 450, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 65097, 65319] 86337 (.node [4, 56, 146, 292, 448, 65097, 65287] 86337 (.node [4, 56, 146, 292, 448, 65031, 65485] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 448, 65101, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 292, 502, 65031, 65481] 86339 (.node [4, 56, 146, 292, 480, 65031, 65097] 90433 .leaf .leaf) (.node [4, 56, 146, 294, 448, 65025, 65097] 86339 .leaf .leaf)))) (.node [4, 56, 146, 438, 484, 65031, 65481] 86339 (.node [4, 56, 146, 294, 448, 65097, 65319] 86339 (.node [4, 56, 146, 294, 448, 65087, 65097] 86339 (.node [4, 56, 146, 294, 448, 65031, 65481] 86339 (.node [4, 56, 146, 294, 448, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 294, 448, 65097, 65175] 86339 .leaf .leaf)) (.node [4, 56, 146, 316, 484, 65031, 65481] 86339 (.node [4, 56, 146, 316, 448, 65097, 65319] 86337 .leaf .leaf) (.node [4, 56, 146, 438, 448, 65097, 65319] 86339 .leaf .leaf))) (.node [4, 56, 146, 448, 470, 65097, 65319] 86337 (.node [4, 56, 146, 448, 466, 65097, 65319] 86337 (.node [4, 56, 146, 448, 452, 65101, 65319] 86337 (.node [4, 56, 146, 448, 452, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 466, 65101, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 480, 65097, 65319] 86337 (.node [4, 56, 146, 448, 480, 65031, 65097] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 484, 65031, 65097] 86337 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLRLL_ok : bank5LLRLL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LLRLR : Cache := (.node [4, 56, 146, 448, 65029, 65097, 65319] 86337 (.node [4, 56, 146, 448, 504, 65097, 65319] 86337 (.node [4, 56, 146, 448, 484, 65097, 65319] 86337 (.node [4, 56, 146, 448, 484, 65031, 65485] 86337 (.node [4, 56, 146, 448, 484, 65031, 65481] 86337 (.node [4, 56, 146, 448, 484, 65031, 65113] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 484, 65063, 65097] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 502, 65097, 65319] 86339 (.node [4, 56, 146, 448, 486, 65031, 65097] 86339 (.node [4, 56, 146, 448, 484, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 504, 65063, 65097] 86337 .leaf .leaf))) (.node [4, 56, 146, 448, 65025, 65097, 65511] 86337 (.node [4, 56, 146, 448, 508, 65097, 65319] 86337 (.node [4, 56, 146, 448, 506, 65097, 65319] 91441 (.node [4, 56, 146, 448, 504, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65025, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65025, 65243, 65319] 86321 (.node [4, 56, 146, 448, 65025, 65101, 65319] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65027, 65097, 65319] 86337 .leaf .leaf)))) (.node [4, 56, 146, 448, 65063, 65097] 86337 (.node [4, 56, 146, 448, 65031, 65101, 65319] 86337 (.node [4, 56, 146, 448, 65031, 65097, 65319] 86337 (.node [4, 56, 146, 448, 65031, 65063, 65097] 86337 (.node [4, 56, 146, 448, 65029, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65031, 65097, 65511] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65031, 65319, 65481] 86337 (.node [4, 56, 146, 448, 65031, 65101, 65511] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65031, 65481, 65511] 86337 .leaf .leaf))) (.node [4, 56, 146, 448, 65097, 65103, 65319] 86337 (.node [4, 56, 146, 448, 65089, 65097, 65319] 86337 (.node [4, 56, 146, 448, 65087, 65097, 65511] 86337 (.node [4, 56, 146, 448, 65087, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65101, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65097, 65145, 65319] 86337 (.node [4, 56, 146, 448, 65097, 65129, 65319] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65149, 65319] 86337 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLRLR_ok : bank5LLRLR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LLRL : Cache := .node [4, 56, 146, 448, 484, 65031, 65101] 86337 bank5LLRLL bank5LLRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLRL_ok : bank5LLRL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LLRLL_ok bank5LLRLR_ok
def bank5LLRRL : Cache := (.node [4, 56, 146, 448, 65097, 65319, 65517] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65463] 86337 (.node [4, 56, 146, 448, 65097, 65287, 65319] 86337 (.node [4, 56, 146, 448, 65097, 65247, 65319] 86337 (.node [4, 56, 146, 448, 65097, 65243, 65319] 86337 (.node [4, 56, 146, 448, 65097, 65175, 65511] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65275, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65097, 65319, 65389] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65343] 86337 (.node [4, 56, 146, 448, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65319, 65391] 86337 .leaf .leaf))) (.node [4, 56, 146, 448, 65097, 65319, 65487] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65481] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65479] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65471] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65319, 65485] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65097, 65319, 65499] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65495] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65319, 65511] 86337 .leaf .leaf)))) (.node [4, 56, 146, 448, 65101, 65247, 65319] 86337 (.node [4, 56, 146, 448, 65097, 65463, 65511] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65529] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65527] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65519] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65343, 65511] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65101, 65149, 65319] 86337 (.node [4, 56, 146, 448, 65101, 65145, 65319] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65101, 65243, 65319] 86337 .leaf .leaf))) (.node [4, 56, 146, 448, 65101, 65319, 65479] 86337 (.node [4, 56, 146, 448, 65101, 65319, 65391] 86337 (.node [4, 56, 146, 448, 65101, 65319, 65343] 86337 (.node [4, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65101, 65319, 65463] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65101, 65319, 65485] 86337 (.node [4, 56, 146, 448, 65101, 65319, 65481] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65101, 65319, 65511] 86337 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLRRL_ok : bank5LLRRL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LLRRR : Cache := (.node [4, 56, 146, 480, 65097, 65319] 0 (.node [4, 56, 146, 466, 65097, 65319, 65479] 91441 (.node [4, 56, 146, 452, 504, 65097, 65319] 86337 (.node [4, 56, 146, 450, 486, 65031, 65097] 0 (.node [4, 56, 146, 450, 484, 65031, 65097] 0 (.node [4, 56, 146, 448, 65243, 65319, 65481] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 452, 466, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 466, 484, 65097, 65319] 0 (.node [4, 56, 146, 466, 484, 65031, 65101] 0 (.node [4, 56, 146, 464, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 466, 65031, 65097, 65511] 91441 .leaf .leaf))) (.node [4, 56, 146, 480, 504, 65031, 65097] 0 (.node [4, 56, 146, 480, 484, 65031, 65097] 0 (.node [4, 56, 146, 466, 65097, 65319, 65511] 91441 (.node [4, 56, 146, 466, 65097, 65319, 65481] 86339 .leaf .leaf) .leaf) (.node [4, 56, 146, 480, 498, 65031, 65097] 0 .leaf .leaf)) (.node [4, 56, 146, 480, 65031, 65097, 65479] 0 (.node [4, 56, 146, 480, 65031, 65097] 0 .leaf .leaf) (.node [4, 56, 146, 480, 65031, 65097, 65511] 0 .leaf .leaf)))) (.node [4, 56, 146, 484, 65031, 65097, 65499] 86339 (.node [4, 56, 146, 484, 506, 65031, 65097] 0 (.node [4, 56, 146, 484, 504, 65031, 65101] 0 (.node [4, 56, 146, 484, 504, 65031, 65097] 86339 (.node [4, 56, 146, 484, 502, 65031, 65481] 86339 .leaf .leaf) .leaf) (.node [4, 56, 146, 484, 504, 65097, 65319] 0 .leaf .leaf)) (.node [4, 56, 146, 484, 65025, 65031, 65481] 86339 (.node [4, 56, 146, 484, 508, 65031, 65481] 86339 .leaf .leaf) (.node [4, 56, 146, 484, 65031, 65087, 65481] 86337 .leaf .leaf))) (.node [4, 56, 146, 484, 65031, 65481, 65487] 86339 (.node [4, 56, 146, 484, 65031, 65319, 65481] 98593 (.node [4, 56, 146, 484, 65031, 65175, 65481] 86339 (.node [4, 56, 146, 484, 65031, 65097, 65529] 86339 .leaf .leaf) .leaf) (.node [4, 56, 146, 484, 65031, 65481, 65485] 86339 .leaf .leaf)) (.node [4, 56, 146, 484, 65031, 65481, 65511] 90401 (.node [4, 56, 146, 484, 65031, 65481, 65499] 86339 .leaf .leaf) (.node [4, 56, 146, 484, 65031, 65481, 65517] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLRRR_ok : bank5LLRRR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LLRR : Cache := .node [4, 56, 146, 448, 65145, 65243, 65319] 90433 bank5LLRRL bank5LLRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLRR_ok : bank5LLRR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LLRRL_ok bank5LLRRR_ok
def bank5LLR : Cache := .node [4, 56, 146, 448, 65097, 65175, 65319] 86337 bank5LLRL bank5LLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLR_ok : bank5LLR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LLRL_ok bank5LLRR_ok
def bank5LL : Cache := .node [4, 56, 146, 288, 448, 65031, 65101] 86337 bank5LLL bank5LLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LL_ok : bank5LL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LLL_ok bank5LLR_ok
def bank5LRLLL : Cache := (.node [4, 56, 292, 466, 484, 65031, 65101] 90433 (.node [4, 56, 186, 448, 65097, 65243, 65319] 90417 (.node [4, 56, 150, 186, 448, 65097, 65319] 91441 (.node [4, 56, 146, 504, 65097, 65319, 65479] 91441 (.node [4, 56, 146, 504, 65031, 65097, 65511] 0 (.node [4, 56, 146, 484, 65097, 65319, 65481] 86339 .leaf .leaf) .leaf) (.node [4, 56, 146, 504, 65097, 65319, 65511] 0 .leaf .leaf)) (.node [4, 56, 150, 466, 484, 65031, 65097] 86339 (.node [4, 56, 150, 448, 65097, 65243, 65319] 86337 (.node [4, 56, 150, 448, 466, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 186, 448, 466, 65097, 65319] 91457 .leaf .leaf))) (.node [4, 56, 288, 448, 466, 65031, 65097] 86337 (.node [4, 56, 256, 466, 484, 65031, 65097] 86337 (.node [4, 56, 256, 448, 466, 65097, 65319] 86337 (.node [4, 56, 186, 466, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 56, 258, 448, 466, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 292, 448, 466, 65031, 65101] 86337 (.node [4, 56, 292, 448, 466, 65031, 65097] 86337 .leaf .leaf) (.node [4, 56, 292, 448, 466, 65097, 65319] 86337 .leaf .leaf)))) (.node [4, 56, 438, 466, 484, 65031, 65097] 86339 (.node [4, 56, 292, 466, 65097, 65319, 65511] 91457 (.node [4, 56, 292, 466, 65031, 65097, 65517] 86339 (.node [4, 56, 292, 466, 65031, 65097, 65511] 0 (.node [4, 56, 292, 466, 484, 65097, 65319] 90433 .leaf .leaf) .leaf) (.node [4, 56, 292, 466, 65097, 65319, 65479] 91457 .leaf .leaf)) (.node [4, 56, 294, 448, 65031, 65097, 65243] 86339 (.node [4, 56, 294, 448, 466, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 316, 466, 484, 65031, 65097] 86339 .leaf .leaf))) (.node [4, 56, 448, 466, 484, 65097, 65319] 86337 (.node [4, 56, 448, 466, 484, 65031, 65097] 86337 (.node [4, 56, 448, 466, 470, 65097, 65319] 86337 (.node [4, 56, 448, 452, 466, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 448, 466, 484, 65031, 65101] 86337 .leaf .leaf)) (.node [4, 56, 448, 466, 506, 65097, 65319] 91457 (.node [4, 56, 448, 466, 504, 65097, 65319] 86337 .leaf .leaf) (.node [4, 56, 448, 466, 65025, 65097, 65319] 86337 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRLLL_ok : bank5LRLLL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LRLLR : Cache := (.node [4, 56, 466, 484, 508, 65031, 65097] 86339 (.node [4, 56, 448, 466, 65097, 65319, 65481] 86337 (.node [4, 56, 448, 466, 65097, 65319] 86337 (.node [4, 56, 448, 466, 65097, 65145, 65319] 86337 (.node [4, 56, 448, 466, 65097, 65101, 65319] 86337 (.node [4, 56, 448, 466, 65031, 65097, 65511] 86337 .leaf .leaf) .leaf) (.node [4, 56, 448, 466, 65097, 65243, 65319] 86337 .leaf .leaf)) (.node [4, 56, 448, 466, 65097, 65319, 65463] 86337 (.node [4, 56, 448, 466, 65097, 65319, 65391] 86337 (.node [4, 56, 448, 466, 65097, 65319, 65343] 86337 .leaf .leaf) .leaf) (.node [4, 56, 448, 466, 65097, 65319, 65479] 86337 .leaf .leaf))) (.node [4, 56, 452, 466, 65097, 65319] 86337 (.node [4, 56, 448, 466, 65097, 65319, 65527] 86337 (.node [4, 56, 448, 466, 65097, 65319, 65511] 86337 (.node [4, 56, 448, 466, 65097, 65319, 65499] 86337 .leaf .leaf) .leaf) (.node [4, 56, 448, 466, 65101, 65319] 86337 .leaf .leaf)) (.node [4, 56, 466, 484, 502, 65031, 65097] 86339 (.node [4, 56, 466, 470, 484, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 466, 484, 506, 65031, 65097] 0 .leaf .leaf)))) (.node [4, 56, 466, 484, 65031, 65097, 65389] 86339 (.node [4, 56, 466, 484, 65031, 65097, 65145] 86339 (.node [4, 56, 466, 484, 65031, 65097, 65101] 86339 (.node [4, 56, 466, 484, 65031, 65087, 65097] 86337 (.node [4, 56, 466, 484, 65025, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [4, 56, 466, 484, 65031, 65097, 65103] 86339 .leaf .leaf)) (.node [4, 56, 466, 484, 65031, 65097, 65243] 86339 (.node [4, 56, 466, 484, 65031, 65097, 65175] 86339 .leaf .leaf) (.node [4, 56, 466, 484, 65031, 65097, 65319] 0 .leaf .leaf))) (.node [4, 56, 466, 484, 65031, 65101] 0 (.node [4, 56, 466, 484, 65031, 65097, 65511] 0 (.node [4, 56, 466, 484, 65031, 65097, 65499] 86339 (.node [4, 56, 466, 484, 65031, 65097, 65495] 86339 .leaf .leaf) .leaf) (.node [4, 56, 466, 484, 65031, 65097, 65517] 86339 .leaf .leaf)) (.node [4, 56, 466, 65031, 65097, 65319, 65479] 91457 (.node [4, 56, 466, 484, 65097, 65319] 0 .leaf .leaf) (.node [4, 56, 466, 65031, 65097, 65319, 65511] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRLLR_ok : bank5LRLLR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LRLL : Cache := .node [4, 56, 448, 466, 65031, 65097, 65319] 86337 bank5LRLLL bank5LRLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRLL_ok : bank5LRLL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LRLLL_ok bank5LRLLR_ok
def bank5LRLRL : Cache := (.node [6, 56, 146, 292, 450, 65031, 65097] 86339 (.node [4, 146, 288, 312, 448, 65031, 65097] 86337 (.node [4, 60, 146, 288, 448, 65031, 65097] 86337 (.node [4, 56, 466, 65097, 65319, 65511] 91457 (.node [4, 56, 466, 65097, 65319, 65481] 86339 (.node [4, 56, 466, 65097, 65319, 65479] 91457 .leaf .leaf) .leaf) (.node [4, 60, 146, 186, 448, 65097, 65319] 91441 .leaf .leaf)) (.node [4, 60, 146, 484, 504, 65031, 65097] 86339 (.node [4, 60, 146, 448, 65097, 65145, 65319] 86337 (.node [4, 60, 146, 448, 504, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 146, 186, 448, 65097, 65145, 65319] 91441 .leaf .leaf))) (.node [4, 146, 448, 504, 65097, 65319, 65343] 86337 (.node [4, 146, 316, 484, 504, 65031, 65097] 86339 (.node [4, 146, 316, 448, 504, 65097, 65319] 86337 (.node [4, 146, 292, 504, 65087, 65097, 65479] 86337 .leaf .leaf) .leaf) (.node [4, 146, 448, 504, 65087, 65097, 65319] 86337 .leaf .leaf)) (.node [6, 56, 146, 292, 448, 65031, 65097] 86339 (.node [4, 146, 484, 504, 65031, 65087, 65097] 86337 .leaf .leaf) (.node [6, 56, 146, 292, 448, 65097, 65175] 86339 .leaf .leaf)))) (.node [8, 56, 146, 448, 65101, 65319] 86337 (.node [8, 56, 146, 292, 450, 65031, 65097] 86339 (.node [8, 32, 146, 316, 448, 65031, 65097] 86337 (.node [8, 16, 178, 292, 448, 65031, 65097] 86339 (.node [6, 56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [8, 56, 146, 292, 448, 65031, 65101] 86337 .leaf .leaf)) (.node [8, 56, 146, 448, 484, 65031, 65101] 86337 (.node [8, 56, 146, 292, 480, 65031, 65097] 86339 .leaf .leaf) (.node [8, 56, 146, 448, 65097, 65101, 65319] 86337 .leaf .leaf))) (.node [16, 56, 146, 292, 448, 65031, 65101] 91443 (.node [16, 56, 130, 292, 448, 65031, 65097] 86323 (.node [16, 32, 146, 316, 448, 65031, 65097] 86339 (.node [8, 56, 292, 466, 65031, 65097, 65511] 86339 .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [16, 56, 146, 292, 450, 65031, 65097] 91443 (.node [16, 56, 146, 292, 448, 65031, 65113] 86323 .leaf .leaf) (.node [16, 56, 146, 292, 480, 65031, 65097] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRLRL_ok : bank5LRLRL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LRLRR : Cache := (.node [16, 178, 186, 292, 448, 65031, 65097] 86339 (.node [16, 56, 292, 450, 486, 65031, 65097] 0 (.node [16, 56, 178, 292, 448, 65031, 65481] 86339 (.node [16, 56, 178, 292, 448, 65031, 65097] 86339 (.node [16, 56, 146, 448, 65101, 65319] 91441 (.node [16, 56, 146, 448, 65097, 65101, 65319] 91441 .leaf .leaf) .leaf) (.node [16, 56, 178, 292, 448, 65031, 65113] 0 .leaf .leaf)) (.node [16, 56, 186, 292, 448, 65031, 65097] 86323 (.node [16, 56, 178, 448, 65031, 65097, 65389] 86339 (.node [16, 56, 178, 448, 484, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [16, 56, 292, 448, 498, 65031, 65097] 86339 .leaf .leaf))) (.node [16, 56, 292, 480, 498, 65031, 65097] 0 (.node [16, 56, 292, 450, 65031, 65097] 0 (.node [16, 56, 292, 450, 506, 65031, 65097] 0 (.node [16, 56, 292, 450, 504, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [16, 56, 292, 466, 65031, 65097, 65511] 0 .leaf .leaf)) (.node [16, 146, 186, 292, 448, 65031, 65097] 86323 (.node [16, 56, 292, 506, 65031, 65097, 65479] 0 .leaf .leaf) (.node [16, 146, 292, 504, 65087, 65097, 65479] 86323 .leaf .leaf)))) (.node [16, 186, 292, 504, 65031, 65097, 65479] 90417 (.node [16, 186, 292, 448, 65031, 65097, 65319] 90417 (.node [16, 186, 292, 294, 448, 65031, 65097] 0 (.node [16, 178, 292, 448, 65031, 65087, 65097] 86339 (.node [16, 178, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [16, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [16, 186, 292, 448, 65031, 65097, 65511] 90417 (.node [16, 186, 292, 448, 65031, 65097, 65391] 86323 .leaf .leaf) (.node [16, 186, 292, 448, 65097, 65175, 65479] 86323 .leaf .leaf))) (.node [32, 56, 60, 146, 448, 65031, 65097] 86339 (.node [24, 56, 146, 292, 448, 65031, 65113] 86339 (.node [20, 56, 146, 448, 484, 65031, 65097] 0 (.node [20, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [32, 36, 56, 146, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 56, 146, 260, 480, 65031, 65097] 90433 (.node [32, 56, 146, 260, 448, 65031, 65097] 86337 .leaf .leaf) (.node [32, 56, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRLRR_ok : bank5LRLRR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LRLR : Cache := .node [16, 56, 146, 448, 484, 65031, 65101] 91443 bank5LRLRL bank5LRLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRLR_ok : bank5LRLR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LRLRL_ok bank5LRLRR_ok
def bank5LRL : Cache := .node [4, 56, 466, 65031, 65097, 65511] 0 bank5LRLL bank5LRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRL_ok : bank5LRL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LRLL_ok bank5LRLR_ok
def bank5LRRLL : Cache := (.node [32, 56, 146, 484, 498, 65031, 65097] 86339 (.node [32, 56, 146, 448, 504, 65031, 65101] 0 (.node [32, 56, 146, 316, 448, 65031, 65097] 86339 (.node [32, 56, 146, 292, 450, 65097, 65175] 0 (.node [32, 56, 146, 292, 450, 65031, 65097] 0 (.node [32, 56, 146, 292, 448, 65031, 65113] 90433 .leaf .leaf) .leaf) (.node [32, 56, 146, 292, 480, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 56, 146, 448, 452, 65031, 65097] 86337 (.node [32, 56, 146, 316, 480, 65031, 65097] 98627 (.node [32, 56, 146, 316, 450, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [32, 56, 146, 448, 484, 65031, 65101] 0 .leaf .leaf))) (.node [32, 56, 146, 448, 65101, 65319] 0 (.node [32, 56, 146, 448, 65031, 65101] 0 (.node [32, 56, 146, 448, 65031, 65097, 65101] 86339 (.node [32, 56, 146, 448, 508, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [32, 56, 146, 448, 65097, 65101, 65319] 86339 .leaf .leaf)) (.node [32, 56, 146, 480, 484, 65031, 65097] 86339 (.node [32, 56, 146, 452, 504, 65031, 65097] 94531 .leaf .leaf) (.node [32, 56, 146, 480, 65031, 65097, 65389] 86339 .leaf .leaf)))) (.node [32, 146, 178, 316, 448, 65031, 65097] 86339 (.node [32, 60, 146, 448, 504, 65031, 65097] 86339 (.node [32, 56, 292, 466, 65031, 65097, 65511] 86339 (.node [32, 56, 292, 466, 65031, 65097, 65479] 86339 (.node [32, 56, 292, 450, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [32, 60, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 64, 146, 316, 448, 65031, 65097] 86337 (.node [32, 60, 146, 448, 65031, 65097] 86339 .leaf .leaf) (.node [32, 128, 146, 316, 448, 65031, 65097] 86337 .leaf .leaf))) (.node [32, 146, 292, 504, 65087, 65097, 65479] 86339 (.node [32, 146, 292, 316, 448, 65031, 65097] 86339 (.node [32, 146, 256, 316, 484, 65031, 65097] 86339 (.node [32, 146, 256, 316, 448, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [32, 146, 292, 316, 480, 65031, 65097] 90433 .leaf .leaf)) (.node [32, 146, 316, 446, 448, 65031, 65097] 86339 (.node [32, 146, 294, 316, 448, 65031, 65097] 86339 .leaf .leaf) (.node [32, 146, 316, 448, 466, 65031, 65097] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRRLL_ok : bank5LRRLL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LRRLR : Cache := (.node [32, 146, 316, 466, 484, 65031, 65097] 98627 (.node [32, 146, 316, 448, 65031, 65097, 65319] 86339 (.node [32, 146, 316, 448, 65031, 65097] 86339 (.node [32, 146, 316, 448, 65025, 65031, 65097] 86339 (.node [32, 146, 316, 448, 508, 65031, 65097] 86339 (.node [32, 146, 316, 448, 502, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [32, 146, 316, 448, 65031, 65063, 65097] 86339 .leaf .leaf)) (.node [32, 146, 316, 448, 65031, 65097, 65175] 0 (.node [32, 146, 316, 448, 65031, 65097, 65129] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65103] 86339 .leaf .leaf) .leaf) (.node [32, 146, 316, 448, 65031, 65097, 65243] 86339 .leaf .leaf))) (.node [32, 146, 316, 448, 65031, 65097, 65481] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65405] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65391] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65343] 86337 .leaf .leaf) .leaf) (.node [32, 146, 316, 448, 65031, 65097, 65479] 86339 .leaf .leaf)) (.node [32, 146, 316, 448, 65031, 65097, 65517] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65511] 86339 .leaf .leaf) (.node [32, 146, 316, 450, 65031, 65097] 0 .leaf .leaf)))) (.node [34, 56, 292, 448, 65097, 65175] 0 (.node [32, 146, 316, 484, 65031, 65097, 65481] 86339 (.node [32, 146, 316, 480, 65031, 65097] 98627 (.node [32, 146, 316, 480, 498, 65031, 65097] 98627 (.node [32, 146, 316, 480, 484, 65031, 65097] 98627 .leaf .leaf) .leaf) (.node [32, 146, 316, 480, 65031, 65097, 65479] 98627 .leaf .leaf)) (.node [34, 56, 146, 292, 448, 65031, 65097] 0 (.node [32, 146, 316, 504, 65031, 65097, 65479] 98627 .leaf .leaf) (.node [34, 56, 186, 292, 448, 65097, 65175] 0 .leaf .leaf))) (.node [36, 56, 146, 448, 65031, 65097] 86339 (.node [36, 56, 146, 448, 484, 65031, 65097] 86339 (.node [34, 146, 316, 448, 65031, 65097] 0 (.node [34, 146, 186, 316, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [36, 56, 146, 448, 504, 65031, 65097] 86339 .leaf .leaf)) (.node [40, 146, 316, 448, 65031, 65097, 65319] 86339 (.node [40, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf) (.node [42, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRRLR_ok : bank5LRRLR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LRRL : Cache := .node [32, 146, 316, 448, 480, 65031, 65097] 86339 bank5LRRLL bank5LRRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRRL_ok : bank5LRRL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LRRLL_ok bank5LRRLR_ok
def bank5LRRRL : Cache := (.node [56, 60, 292, 466, 484, 65031, 65097] 86339 (.node [56, 60, 146, 448, 484, 65031, 65101] 86339 (.node [56, 60, 146, 288, 448, 65031, 65097] 86339 (.node [56, 58, 146, 292, 450, 65031, 65097] 86339 (.node [48, 146, 292, 316, 448, 65031, 65097] 86339 (.node [48, 56, 146, 292, 480, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 60, 146, 150, 448, 65097, 65319] 91441 .leaf .leaf)) (.node [56, 60, 146, 294, 448, 65031, 65097] 86339 (.node [56, 60, 146, 292, 484, 65031, 65481] 86339 (.node [56, 60, 146, 292, 448, 65031, 65101] 86339 .leaf .leaf) .leaf) (.node [56, 60, 146, 448, 452, 65097, 65319] 86337 .leaf .leaf))) (.node [56, 60, 146, 448, 65101, 65319] 0 (.node [56, 60, 146, 448, 65097, 65101, 65319] 86339 (.node [56, 60, 146, 448, 65031, 65097, 65511] 86339 (.node [56, 60, 146, 448, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 60, 146, 448, 65097, 65319, 65479] 86339 .leaf .leaf)) (.node [56, 60, 146, 484, 504, 65031, 65097] 86339 (.node [56, 60, 146, 466, 484, 65031, 65097] 86339 .leaf .leaf) (.node [56, 60, 146, 484, 65031, 65481] 86339 .leaf .leaf)))) (.node [56, 64, 292, 466, 65031, 65097, 65511] 86339 (.node [56, 64, 146, 292, 480, 65031, 65097] 86339 (.node [56, 64, 146, 292, 448, 65031, 65113] 86323 (.node [56, 64, 146, 292, 448, 65031, 65101] 86337 (.node [56, 60, 466, 484, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 64, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 64, 146, 448, 65097, 65101, 65319] 86337 (.node [56, 64, 146, 448, 484, 65031, 65101] 86337 .leaf .leaf) (.node [56, 64, 146, 448, 65101, 65319] 86337 .leaf .leaf))) (.node [56, 128, 146, 292, 448, 65031, 65101] 86337 (.node [56, 72, 146, 292, 448, 65031, 65101] 86337 (.node [56, 68, 146, 448, 484, 65031, 65101] 86337 (.node [56, 68, 146, 292, 448, 65031, 65101] 86337 .leaf .leaf) .leaf) (.node [56, 72, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 128, 146, 292, 480, 65031, 65097] 86339 (.node [56, 128, 146, 292, 448, 65031, 65113] 86323 .leaf .leaf) (.node [56, 128, 146, 292, 498, 65031, 65097] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRRRL_ok : bank5LRRRL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LRRRR : Cache := (.node [56, 144, 146, 292, 448, 65031, 65097] 86323 (.node [56, 130, 292, 448, 65097, 65175] 86339 (.node [56, 130, 146, 292, 450, 65031, 65097] 86339 (.node [56, 130, 146, 292, 448, 65031, 65097] 86339 (.node [56, 128, 146, 448, 65101, 65319] 86337 (.node [56, 128, 146, 448, 65097, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 130, 146, 292, 448, 65097, 65175] 86339 .leaf .leaf)) (.node [56, 130, 186, 292, 448, 65097, 65175] 86339 (.node [56, 130, 146, 292, 480, 65031, 65097] 0 (.node [56, 130, 146, 292, 466, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 130, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf))) (.node [56, 130, 292, 466, 65031, 65097, 65319] 86339 (.node [56, 130, 292, 448, 65097, 65175, 65511] 86339 (.node [56, 130, 292, 448, 65097, 65175, 65479] 86339 (.node [56, 130, 292, 448, 65097, 65175, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 130, 292, 466, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 130, 292, 504, 65031, 65097, 65495] 90433 (.node [56, 130, 292, 466, 65031, 65097, 65511] 86339 .leaf .leaf) (.node [56, 130, 292, 504, 65097, 65175, 65479] 0 .leaf .leaf)))) (.node [56, 146, 150, 292, 484, 65031, 65481] 86339 (.node [56, 144, 292, 506, 65031, 65097, 65479] 0 (.node [56, 144, 292, 450, 504, 65031, 65097] 0 (.node [56, 144, 146, 292, 450, 65031, 65097] 91443 (.node [56, 144, 146, 292, 448, 65031, 65101] 91443 .leaf .leaf) .leaf) (.node [56, 144, 292, 450, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 150, 292, 448, 65031, 65101] 86339 (.node [56, 146, 148, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 150, 292, 448, 65097, 65319] 86339 .leaf .leaf))) (.node [56, 146, 150, 466, 484, 65031, 65097] 86339 (.node [56, 146, 150, 448, 65097, 65101, 65319] 86339 (.node [56, 146, 150, 448, 484, 65097, 65319] 86339 (.node [56, 146, 150, 448, 484, 65031, 65101] 86339 .leaf .leaf) .leaf) (.node [56, 146, 150, 448, 65101, 65319] 91441 .leaf .leaf)) (.node [56, 146, 150, 484, 65031, 65481] 86339 (.node [56, 146, 150, 484, 504, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 162, 292, 448, 65031, 65097] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRRRR_ok : bank5LRRRR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LRRR : Cache := .node [56, 128, 146, 448, 484, 65031, 65101] 86337 bank5LRRRL bank5LRRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRRR_ok : bank5LRRR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LRRRL_ok bank5LRRRR_ok
def bank5LRR : Cache := .node [48, 56, 146, 292, 448, 65031, 65097] 86339 bank5LRRL bank5LRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRR_ok : bank5LRR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LRRL_ok bank5LRRR_ok
def bank5LR : Cache := .node [32, 56, 146, 292, 448, 65031, 65101] 90433 bank5LRL bank5LRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LR_ok : bank5LR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LRL_ok bank5LRR_ok
def bank5L : Cache := .node [4, 56, 146, 484, 65031, 65481, 65529] 86339 bank5LL bank5LR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5L_ok : bank5L.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LL_ok bank5LR_ok
def bank5RLLLL : Cache := (.node [56, 146, 256, 292, 486, 65031, 65097] 86339 (.node [56, 146, 186, 292, 480, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097] 86339 (.node [56, 146, 178, 292, 480, 65031, 65097] 86339 (.node [56, 146, 178, 292, 448, 65031, 65113] 0 (.node [56, 146, 178, 292, 448, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 146, 182, 292, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 186, 292, 448, 65097, 65159] 86339 (.node [56, 146, 186, 292, 448, 65031, 65113] 0 (.node [56, 146, 186, 292, 448, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 450, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 190, 448, 484, 65031, 65097] 86323 (.node [56, 146, 186, 448, 65101, 65319] 0 (.node [56, 146, 186, 448, 65097, 65101, 65319] 0 (.node [56, 146, 186, 448, 484, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 146, 190, 292, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [56, 146, 256, 292, 448, 65031, 65113] 86323 (.node [56, 146, 256, 292, 448, 65031, 65101] 86337 .leaf .leaf) (.node [56, 146, 256, 292, 450, 65031, 65097] 86339 .leaf .leaf)))) (.node [56, 146, 260, 448, 65031, 65319, 65481] 86337 (.node [56, 146, 260, 292, 480, 65031, 65097] 90433 (.node [56, 146, 256, 448, 65101, 65319] 86337 (.node [56, 146, 256, 448, 65097, 65101, 65319] 86337 (.node [56, 146, 256, 448, 484, 65031, 65101] 86337 .leaf .leaf) .leaf) (.node [56, 146, 260, 292, 448, 65031, 65097] 86337 .leaf .leaf)) (.node [56, 146, 260, 448, 65031, 65097, 65511] 86337 (.node [56, 146, 260, 448, 65031, 65097, 65319] 86337 .leaf .leaf) (.node [56, 146, 260, 448, 65031, 65319, 65357] 86337 .leaf .leaf))) (.node [56, 146, 260, 480, 65031, 65097, 65479] 0 (.node [56, 146, 260, 448, 65097, 65175, 65319] 86337 (.node [56, 146, 260, 448, 65097, 65103, 65319] 86337 (.node [56, 146, 260, 448, 65087, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 260, 480, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 288, 292, 448, 65031, 65097] 86339 (.node [56, 146, 260, 504, 65031, 65097, 65511] 0 .leaf .leaf) (.node [56, 146, 288, 292, 448, 65031, 65101] 90433 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLLLL_ok : bank5RLLLL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RLLLR : Cache := (.node [56, 146, 292, 316, 448, 65031, 65101] 86339 (.node [56, 146, 288, 508, 65031, 65097, 65479] 90401 (.node [56, 146, 288, 448, 508, 65031, 65097] 86339 (.node [56, 146, 288, 448, 452, 65031, 65097] 86337 (.node [56, 146, 288, 292, 480, 65031, 65097] 86339 (.node [56, 146, 288, 292, 452, 65031, 65097] 90401 .leaf .leaf) .leaf) (.node [56, 146, 288, 448, 504, 65031, 65101] 0 .leaf .leaf)) (.node [56, 146, 288, 452, 504, 65031, 65097] 94531 (.node [56, 146, 288, 448, 65031, 65101] 0 (.node [56, 146, 288, 448, 65031, 65097, 65101] 86339 .leaf .leaf) .leaf) (.node [56, 146, 288, 452, 65031, 65097] 90401 .leaf .leaf))) (.node [56, 146, 292, 294, 450, 65031, 65097] 86339 (.node [56, 146, 292, 294, 448, 65031, 65113] 0 (.node [56, 146, 292, 294, 448, 65031, 65101] 0 (.node [56, 146, 292, 294, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 294, 448, 65047, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 310, 448, 65031, 65097] 86339 (.node [56, 146, 292, 300, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf)))) (.node [56, 146, 292, 446, 448, 65031, 65097] 86323 (.node [56, 146, 292, 438, 448, 65031, 65101] 86339 (.node [56, 146, 292, 316, 480, 65031, 65097] 0 (.node [56, 146, 292, 316, 450, 65031, 65097] 0 (.node [56, 146, 292, 316, 448, 65031, 65113] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 318, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [56, 146, 292, 438, 450, 65031, 65097] 86339 (.node [56, 146, 292, 438, 448, 65031, 65113] 86339 .leaf .leaf) (.node [56, 146, 292, 438, 480, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 466, 65031, 65113] 86339 (.node [56, 146, 292, 448, 452, 65031, 65101] 86337 (.node [56, 146, 292, 448, 452, 65031, 65097] 86337 (.node [56, 146, 292, 448, 450, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 466, 65031, 65101] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 484, 65031, 65101] 86339 (.node [56, 146, 292, 448, 480, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 484, 65031, 65113] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLLLR_ok : bank5RLLLR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RLLL : Cache := .node [56, 146, 288, 292, 450, 65031, 65097] 0 bank5RLLLL bank5RLLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLLL_ok : bank5RLLL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RLLLL_ok bank5RLLLR_ok
def bank5RLLRL : Cache := (.node [56, 146, 292, 448, 65031, 65097, 65159] 86339 (.node [56, 146, 292, 448, 506, 65031, 65101] 0 (.node [56, 146, 292, 448, 504, 65031, 65101] 86339 (.node [56, 146, 292, 448, 502, 65031, 65101] 86339 (.node [56, 146, 292, 448, 486, 65097, 65175] 86339 (.node [56, 146, 292, 448, 484, 65101, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 504, 65101, 65319] 0 (.node [56, 146, 292, 448, 504, 65031, 65485] 86339 (.node [56, 146, 292, 448, 504, 65031, 65113] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 506, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65029, 65031, 65101] 86339 (.node [56, 146, 292, 448, 510, 65031, 65097] 86323 (.node [56, 146, 292, 448, 508, 65031, 65101] 86339 (.node [56, 146, 292, 448, 508, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65025, 65031, 65113] 86323 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65087, 65113] 86323 (.node [56, 146, 292, 448, 65031, 65087, 65101] 86337 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf)))) (.node [56, 146, 292, 448, 65031, 65097, 65463] 86337 (.node [56, 146, 292, 448, 65031, 65097, 65335] 86337 (.node [56, 146, 292, 448, 65031, 65097, 65287] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65207] 86337 (.node [56, 146, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65391] 86323 (.node [56, 146, 292, 448, 65031, 65097, 65343] 86323 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65407] 86323 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65527] 86337 (.node [56, 146, 292, 448, 65031, 65097, 65495] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65471] 86323 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65511] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65101, 65149] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65103] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65101, 65175] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLLRL_ok : bank5RLLRL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RLLRR : Cache := (.node [56, 146, 292, 448, 65031, 65485] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65145] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65485] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65391] 91443 (.node [56, 146, 292, 448, 65031, 65101, 65389] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65101, 65479] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65101, 65533] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65517] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65511] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65113, 65119] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65113, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65319] 0 (.node [56, 146, 292, 448, 65031, 65113, 65243] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65113, 65405] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65113, 65511] 0 (.node [56, 146, 292, 448, 65031, 65113, 65497] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65319, 65357] 0 .leaf .leaf)))) (.node [56, 146, 292, 448, 65097, 65175, 65287] 86339 (.node [56, 146, 292, 448, 65097, 65159] 86339 (.node [56, 146, 292, 448, 65047, 65097, 65511] 86339 (.node [56, 146, 292, 448, 65047, 65097, 65319] 86339 (.node [56, 146, 292, 448, 65031, 65497] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65097, 65101, 65319] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65097, 65159, 65319] 86339 (.node [56, 146, 292, 448, 65097, 65159, 65175] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65097, 65159, 65511] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65097, 65175, 65519] 86323 (.node [56, 146, 292, 448, 65097, 65175, 65479] 86339 (.node [56, 146, 292, 448, 65097, 65175, 65391] 86323 (.node [56, 146, 292, 448, 65097, 65175, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65097, 65175, 65511] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65097, 65247, 65319] 86339 (.node [56, 146, 292, 448, 65097, 65215, 65479] 86323 .leaf .leaf) (.node [56, 146, 292, 448, 65101, 65319] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLLRR_ok : bank5RLLRR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RLLR : Cache := .node [56, 146, 292, 448, 65031, 65101, 65247] 86339 bank5RLLRL bank5RLLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLLR_ok : bank5RLLR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RLLRL_ok bank5RLLRR_ok
def bank5RLL : Cache := .node [56, 146, 292, 448, 484, 65031, 65485] 86339 bank5RLLL bank5RLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLL_ok : bank5RLL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RLLL_ok bank5RLLR_ok
def bank5RLRLL : Cache := (.node [56, 146, 292, 450, 65031, 65097, 65103] 86339 (.node [56, 146, 292, 450, 504, 65097, 65175] 0 (.node [56, 146, 292, 450, 466, 65031, 65097] 86339 (.node [56, 146, 292, 448, 65175, 65319, 65481] 86339 (.node [56, 146, 292, 448, 65101, 65319, 65511] 0 (.node [56, 146, 292, 448, 65101, 65319, 65479] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65175, 65391, 65481] 86323 .leaf .leaf)) (.node [56, 146, 292, 450, 502, 65031, 65097] 86339 (.node [56, 146, 292, 450, 486, 65097, 65175] 0 (.node [56, 146, 292, 450, 486, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 450, 504, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 450, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 450, 508, 65031, 65097] 91443 (.node [56, 146, 292, 450, 506, 65097, 65175] 0 (.node [56, 146, 292, 450, 506, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 450, 510, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 450, 65031, 65097] 86339 (.node [56, 146, 292, 450, 65031, 65087, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 450, 65031, 65097, 65099] 86339 .leaf .leaf)))) (.node [56, 146, 292, 450, 65031, 65097, 65519] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65389] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65243] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65175] 0 (.node [56, 146, 292, 450, 65031, 65097, 65145] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 450, 65031, 65097, 65319] 86339 .leaf .leaf)) (.node [56, 146, 292, 450, 65031, 65097, 65483] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65479] 86339 .leaf .leaf) (.node [56, 146, 292, 450, 65031, 65097, 65511] 86339 .leaf .leaf))) (.node [56, 146, 292, 452, 504, 65031, 65101] 0 (.node [56, 146, 292, 450, 65097, 65175] 0 (.node [56, 146, 292, 450, 65031, 65097, 65531] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65529] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 452, 504, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 452, 506, 65031, 65097] 0 (.node [56, 146, 292, 452, 504, 65031, 65485] 0 .leaf .leaf) (.node [56, 146, 292, 452, 65031, 65097, 65529] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLRLL_ok : bank5RLRLL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RLRLR : Cache := (.node [56, 146, 292, 480, 65031, 65097, 65145] 86339 (.node [56, 146, 292, 480, 504, 65031, 65097] 86339 (.node [56, 146, 292, 466, 65031, 65097, 65519] 86339 (.node [56, 146, 292, 466, 486, 65031, 65097] 86339 (.node [56, 146, 292, 466, 484, 65031, 65101] 0 (.node [56, 146, 292, 464, 65031, 65097, 65511] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 65031, 65097, 65511] 86339 .leaf .leaf)) (.node [56, 146, 292, 480, 498, 65031, 65097] 86339 (.node [56, 146, 292, 480, 484, 65031, 65097] 86339 (.node [56, 146, 292, 466, 65097, 65175, 65511] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 480, 502, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 480, 65031, 65089, 65097] 86339 (.node [56, 146, 292, 480, 65031, 65063, 65097] 86339 (.node [56, 146, 292, 480, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 480, 506, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 480, 65031, 65087, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 480, 65031, 65097, 65103] 86339 (.node [56, 146, 292, 480, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 480, 65031, 65097, 65129] 86339 .leaf .leaf)))) (.node [56, 146, 292, 480, 65031, 65097, 65513] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65243] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 480, 65031, 65097, 65389] 86339 .leaf .leaf)) (.node [56, 146, 292, 480, 65031, 65097, 65495] 90433 (.node [56, 146, 292, 480, 65031, 65097, 65487] 86339 .leaf .leaf) (.node [56, 146, 292, 480, 65031, 65097, 65511] 86339 .leaf .leaf))) (.node [56, 146, 292, 480, 65087, 65097, 65479] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65531] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65527] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65519] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 480, 65063, 65097, 65479] 86339 .leaf .leaf)) (.node [56, 146, 292, 480, 65097, 65175, 65511] 0 (.node [56, 146, 292, 480, 65097, 65175, 65479] 0 .leaf .leaf) (.node [56, 146, 292, 484, 498, 65031, 65097] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLRLR_ok : bank5RLRLR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RLRL : Cache := .node [56, 146, 292, 464, 65031, 65097, 65479] 86339 bank5RLRLL bank5RLRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLRL_ok : bank5RLRL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RLRLL_ok bank5RLRLR_ok
def bank5RLRRL : Cache := (.node [56, 146, 292, 504, 65097, 65175, 65511] 0 (.node [56, 146, 292, 504, 65031, 65097, 65511] 86339 (.node [56, 146, 292, 486, 65031, 65097, 65483] 86339 (.node [56, 146, 292, 486, 504, 65031, 65097] 86339 (.node [56, 146, 292, 484, 65031, 65481, 65485] 86339 (.node [56, 146, 292, 484, 504, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 486, 506, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 498, 65031, 65097, 65513] 86339 (.node [56, 146, 292, 498, 65031, 65097, 65511] 0 (.node [56, 146, 292, 498, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 504, 65031, 65097, 65479] 86339 .leaf .leaf))) (.node [56, 146, 292, 504, 65047, 65097, 65479] 86339 (.node [56, 146, 292, 504, 65031, 65241, 65479] 0 (.node [56, 146, 292, 504, 65031, 65113, 65479] 0 (.node [56, 146, 292, 504, 65031, 65101, 65479] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 504, 65031, 65357, 65479] 0 .leaf .leaf)) (.node [56, 146, 292, 504, 65097, 65159, 65479] 86339 (.node [56, 146, 292, 504, 65063, 65097, 65479] 86339 .leaf .leaf) (.node [56, 146, 292, 504, 65097, 65175, 65479] 86339 .leaf .leaf)))) (.node [56, 146, 294, 448, 452, 65031, 65097] 86339 (.node [56, 146, 292, 506, 65097, 65175, 65479] 0 (.node [56, 146, 292, 506, 65031, 65097, 65511] 0 (.node [56, 146, 292, 506, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 504, 65097, 65215, 65479] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 506, 65087, 65097, 65479] 86339 .leaf .leaf)) (.node [56, 146, 294, 316, 448, 65031, 65481] 86339 (.node [56, 146, 294, 308, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 294, 316, 448, 65097, 65175] 0 .leaf .leaf))) (.node [56, 146, 294, 448, 65031, 65101] 0 (.node [56, 146, 294, 448, 65031, 65097, 65101] 86339 (.node [56, 146, 294, 448, 508, 65031, 65097] 86339 (.node [56, 146, 294, 448, 484, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 294, 448, 65031, 65097, 65405] 86339 .leaf .leaf)) (.node [56, 146, 300, 448, 65031, 65097, 65319] 86339 (.node [56, 146, 294, 448, 65097, 65175, 65389] 86339 .leaf .leaf) (.node [56, 146, 308, 448, 65031, 65097, 65319] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLRRL_ok : bank5RLRRL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RLRRR : Cache := (.node [56, 146, 448, 452, 65031, 65097, 65319] 86337 (.node [56, 146, 316, 450, 486, 65031, 65097] 0 (.node [56, 146, 316, 448, 65031, 65319, 65481] 86339 (.node [56, 146, 316, 448, 65031, 65097, 65319] 86339 (.node [56, 146, 316, 448, 486, 65031, 65097] 86339 (.node [56, 146, 316, 448, 484, 65031, 65101] 86339 .leaf .leaf) .leaf) (.node [56, 146, 316, 448, 65031, 65097, 65511] 86339 .leaf .leaf)) (.node [56, 146, 316, 448, 65097, 65175, 65319] 0 (.node [56, 146, 316, 448, 65097, 65103, 65319] 86339 (.node [56, 146, 316, 448, 65031, 65481, 65511] 86339 .leaf .leaf) .leaf) (.node [56, 146, 316, 448, 65097, 65175, 65511] 0 .leaf .leaf))) (.node [56, 146, 316, 480, 65031, 65097, 65511] 0 (.node [56, 146, 316, 480, 65031, 65097] 0 (.node [56, 146, 316, 480, 498, 65031, 65097] 0 (.node [56, 146, 316, 466, 65031, 65097, 65511] 0 .leaf .leaf) .leaf) (.node [56, 146, 316, 480, 65031, 65097, 65479] 0 .leaf .leaf)) (.node [56, 146, 438, 448, 484, 65031, 65101] 86339 (.node [56, 146, 316, 504, 65031, 65097, 65511] 0 .leaf .leaf) (.node [56, 146, 448, 452, 484, 65031, 65101] 86337 .leaf .leaf)))) (.node [56, 146, 448, 484, 508, 65031, 65101] 86339 (.node [56, 146, 448, 466, 65097, 65101, 65319] 86339 (.node [56, 146, 448, 452, 65101, 65319] 86337 (.node [56, 146, 448, 452, 65097, 65101, 65319] 86337 (.node [56, 146, 448, 452, 65031, 65097, 65511] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 466, 484, 65031, 65101] 86339 .leaf .leaf)) (.node [56, 146, 448, 484, 502, 65031, 65101] 86339 (.node [56, 146, 448, 466, 65101, 65319] 0 .leaf .leaf) (.node [56, 146, 448, 484, 504, 65031, 65101] 86339 .leaf .leaf))) (.node [56, 146, 448, 484, 65031, 65101, 65149] 86339 (.node [56, 146, 448, 484, 65031, 65101] 86339 (.node [56, 146, 448, 484, 65031, 65087, 65101] 86337 (.node [56, 146, 448, 484, 65029, 65031, 65101] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65031, 65101, 65103] 86339 .leaf .leaf)) (.node [56, 146, 448, 484, 65031, 65101, 65247] 86339 (.node [56, 146, 448, 484, 65031, 65101, 65175] 86339 .leaf .leaf) (.node [56, 146, 448, 484, 65031, 65101, 65319] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLRRR_ok : bank5RLRRR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RLRR : Cache := .node [56, 146, 308, 448, 65031, 65097, 65511] 86339 bank5RLRRL bank5RLRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLRR_ok : bank5RLRR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RLRRL_ok bank5RLRRR_ok
def bank5RLR : Cache := .node [56, 146, 292, 484, 504, 65031, 65097] 86339 bank5RLRL bank5RLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLR_ok : bank5RLR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RLRL_ok bank5RLRR_ok
def bank5RL : Cache := .node [56, 146, 292, 448, 65101, 65319, 65391] 91443 bank5RLL bank5RLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RL_ok : bank5RL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RLL_ok bank5RLR_ok
def bank5RRLLL : Cache := (.node [56, 146, 448, 65029, 65097, 65319] 86339 (.node [56, 146, 448, 484, 65101, 65319] 0 (.node [56, 146, 448, 484, 65031, 65113] 86339 (.node [56, 146, 448, 484, 65031, 65101, 65511] 0 (.node [56, 146, 448, 484, 65031, 65101, 65485] 86339 (.node [56, 146, 448, 484, 65031, 65101, 65479] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65031, 65101, 65517] 86339 .leaf .leaf)) (.node [56, 146, 448, 484, 65097, 65175, 65319] 86339 (.node [56, 146, 448, 484, 65097, 65101, 65319] 86339 (.node [56, 146, 448, 484, 65031, 65485] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65097, 65175, 65391] 86323 .leaf .leaf))) (.node [56, 146, 448, 508, 65031, 65097, 65511] 86339 (.node [56, 146, 448, 504, 65101, 65319] 0 (.node [56, 146, 448, 504, 65097, 65101, 65319] 86339 (.node [56, 146, 448, 504, 65031, 65101, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 448, 508, 65031, 65097, 65319] 86339 .leaf .leaf)) (.node [56, 146, 448, 65025, 65101, 65319] 86339 (.node [56, 146, 448, 65025, 65097, 65101, 65319] 86339 .leaf .leaf) (.node [56, 146, 448, 65029, 65097, 65101, 65319] 86339 .leaf .leaf)))) (.node [56, 146, 448, 65031, 65101, 65319, 65511] 0 (.node [56, 146, 448, 65031, 65097, 65319, 65405] 86339 (.node [56, 146, 448, 65031, 65097, 65101, 65511] 86339 (.node [56, 146, 448, 65031, 65097, 65101, 65319] 86339 (.node [56, 146, 448, 65029, 65101, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 448, 65031, 65097, 65319, 65357] 86339 .leaf .leaf)) (.node [56, 146, 448, 65031, 65101, 65319] 0 (.node [56, 146, 448, 65031, 65097, 65405, 65511] 86339 .leaf .leaf) (.node [56, 146, 448, 65031, 65101, 65319, 65479] 0 .leaf .leaf))) (.node [56, 146, 448, 65097, 65101, 65149, 65319] 86339 (.node [56, 146, 448, 65031, 65319, 65357, 65479] 0 (.node [56, 146, 448, 65031, 65319, 65357] 0 (.node [56, 146, 448, 65031, 65101, 65511] 0 .leaf .leaf) .leaf) (.node [56, 146, 448, 65097, 65101, 65145, 65319] 86339 .leaf .leaf)) (.node [56, 146, 448, 65097, 65101, 65247, 65319] 86339 (.node [56, 146, 448, 65097, 65101, 65243, 65319] 86339 .leaf .leaf) (.node [56, 146, 448, 65097, 65101, 65319] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRLLL_ok : bank5RRLLL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RRLLR : Cache := (.node [56, 146, 448, 65101, 65319, 65485] 0 (.node [56, 146, 448, 65101, 65149, 65319] 91441 (.node [56, 146, 448, 65097, 65101, 65319, 65485] 86339 (.node [56, 146, 448, 65097, 65101, 65319, 65479] 86339 (.node [56, 146, 448, 65097, 65101, 65319, 65463] 86337 (.node [56, 146, 448, 65097, 65101, 65319, 65391] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 65097, 65101, 65319, 65481] 86339 .leaf .leaf)) (.node [56, 146, 448, 65097, 65175, 65389, 65511] 86339 (.node [56, 146, 448, 65097, 65175, 65319, 65389] 86339 (.node [56, 146, 448, 65097, 65101, 65319, 65511] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65145, 65319] 91441 .leaf .leaf))) (.node [56, 146, 448, 65101, 65319, 65391] 91441 (.node [56, 146, 448, 65101, 65319] 0 (.node [56, 146, 448, 65101, 65247, 65319] 0 (.node [56, 146, 448, 65101, 65243, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65319, 65343] 86337 .leaf .leaf)) (.node [56, 146, 448, 65101, 65319, 65479] 0 (.node [56, 146, 448, 65101, 65319, 65463] 86337 .leaf .leaf) (.node [56, 146, 448, 65101, 65319, 65481] 86339 .leaf .leaf)))) (.node [56, 146, 480, 484, 498, 65031, 65097] 86339 (.node [56, 146, 466, 470, 484, 65031, 65097] 86339 (.node [56, 146, 452, 484, 504, 65031, 65097] 86339 (.node [56, 146, 450, 486, 65031, 65097, 65389] 86339 (.node [56, 146, 448, 65101, 65319, 65511] 0 .leaf .leaf) .leaf) (.node [56, 146, 452, 504, 65031, 65097, 65319] 0 .leaf .leaf)) (.node [56, 146, 466, 484, 65031, 65101] 0 (.node [56, 146, 466, 484, 65031, 65097, 65101] 86339 .leaf .leaf) (.node [56, 146, 466, 65031, 65097, 65389, 65511] 86339 .leaf .leaf))) (.node [56, 146, 480, 65031, 65097, 65389] 86339 (.node [56, 146, 480, 484, 65031, 65097, 65511] 86339 (.node [56, 146, 480, 484, 65031, 65097, 65479] 86339 (.node [56, 146, 480, 484, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 480, 498, 65031, 65097, 65389] 86339 .leaf .leaf)) (.node [56, 146, 480, 65031, 65097, 65389, 65511] 86339 (.node [56, 146, 480, 65031, 65097, 65389, 65479] 86339 .leaf .leaf) (.node [56, 146, 484, 498, 65031, 65097] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRLLR_ok : bank5RRLLR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RRLL : Cache := .node [56, 146, 448, 65097, 65101, 65319, 65343] 86337 bank5RRLLL bank5RRLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRLL_ok : bank5RRLL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RRLLL_ok bank5RRLLR_ok
def bank5RRLRL : Cache := (.node [56, 178, 292, 448, 65031, 65175, 65481] 86339 (.node [56, 150, 292, 448, 506, 65031, 65097] 86339 (.node [56, 146, 504, 508, 65031, 65097, 65511] 0 (.node [56, 146, 484, 504, 65031, 65101] 0 (.node [56, 146, 484, 504, 65031, 65097, 65101] 86339 (.node [56, 146, 484, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 484, 65031, 65481, 65485] 86339 .leaf .leaf)) (.node [56, 150, 186, 292, 448, 65031, 65097] 86339 (.node [56, 150, 178, 292, 448, 65031, 65097] 86339 (.node [56, 146, 504, 65031, 65097, 65389, 65511] 86339 .leaf .leaf) .leaf) (.node [56, 150, 186, 448, 484, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 178, 292, 448, 65031, 65097, 65113] 86339 (.node [56, 178, 292, 448, 464, 65031, 65097] 86339 (.node [56, 150, 466, 484, 65031, 65097] 86339 (.node [56, 150, 292, 466, 484, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 178, 292, 448, 65031, 65047, 65097] 86339 .leaf .leaf)) (.node [56, 178, 292, 448, 65031, 65097, 65495] 86339 (.node [56, 178, 292, 448, 65031, 65097, 65247] 86339 .leaf .leaf) (.node [56, 178, 292, 448, 65031, 65113] 0 .leaf .leaf)))) (.node [56, 186, 292, 448, 65097, 65159, 65175] 86339 (.node [56, 178, 448, 65031, 65097, 65175, 65389] 86339 (.node [56, 178, 292, 448, 65097, 65175, 65479] 86339 (.node [56, 178, 292, 448, 65097, 65175, 65319] 0 (.node [56, 178, 292, 448, 65097, 65103, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 178, 448, 484, 65031, 65097, 65175] 86339 .leaf .leaf)) (.node [56, 186, 292, 448, 65031, 65097, 65175] 86339 (.node [56, 186, 292, 294, 448, 65097, 65175] 0 .leaf .leaf) (.node [56, 186, 292, 448, 65031, 65113] 0 .leaf .leaf))) (.node [56, 186, 292, 466, 65031, 65097, 65511] 0 (.node [56, 186, 292, 448, 65097, 65175, 65487] 86339 (.node [56, 186, 292, 448, 65097, 65175, 65391] 86323 (.node [56, 186, 292, 448, 65097, 65175, 65319] 0 .leaf .leaf) .leaf) (.node [56, 186, 292, 448, 65097, 65175, 65511] 0 .leaf .leaf)) (.node [56, 186, 292, 504, 65097, 65175, 65479] 0 (.node [56, 186, 292, 466, 65097, 65175, 65479] 0 .leaf .leaf) (.node [56, 186, 292, 506, 65097, 65175, 65479] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRLRL_ok : bank5RRLRL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RRLRR : Cache := (.node [56, 292, 448, 466, 65097, 65175, 65511] 86339 (.node [56, 292, 448, 450, 466, 65097, 65175] 86339 (.node [56, 292, 294, 448, 466, 65097, 65175] 86339 (.node [56, 260, 448, 466, 65031, 65097, 65319] 86337 (.node [56, 258, 292, 466, 65031, 65097, 65511] 86339 (.node [56, 258, 292, 466, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf) (.node [56, 260, 466, 65031, 65097, 65319, 65479] 91457 .leaf .leaf)) (.node [56, 292, 316, 466, 65031, 65097, 65511] 99651 (.node [56, 292, 316, 450, 65097, 65175] 0 (.node [56, 292, 294, 448, 65097, 65175, 65243] 86339 .leaf .leaf) .leaf) (.node [56, 292, 438, 466, 65031, 65097, 65511] 86339 .leaf .leaf))) (.node [56, 292, 448, 466, 65031, 65113] 86339 (.node [56, 292, 448, 466, 504, 65031, 65101] 86339 (.node [56, 292, 448, 466, 484, 65031, 65101] 86339 (.node [56, 292, 448, 450, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 292, 448, 466, 65031, 65101] 86339 .leaf .leaf)) (.node [56, 292, 448, 466, 65097, 65175, 65319] 86339 (.node [56, 292, 448, 466, 65097, 65099, 65175] 86339 .leaf .leaf) (.node [56, 292, 448, 466, 65097, 65175, 65391] 86323 .leaf .leaf)))) (.node [56, 292, 450, 466, 65097, 65175] 0 (.node [56, 292, 450, 466, 506, 65031, 65097] 86339 (.node [56, 292, 450, 466, 486, 65031, 65097] 86339 (.node [56, 292, 448, 506, 65097, 65175, 65479] 86339 (.node [56, 292, 448, 498, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 466, 504, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 292, 450, 466, 65031, 65097, 65319] 86339 (.node [56, 292, 450, 466, 65031, 65097] 86339 .leaf .leaf) (.node [56, 292, 450, 466, 65031, 65097, 65511] 86339 .leaf .leaf))) (.node [56, 292, 450, 504, 65031, 65097, 65243] 86339 (.node [56, 292, 450, 486, 65097, 65175] 0 (.node [56, 292, 450, 486, 65031, 65097, 65243] 86339 (.node [56, 292, 450, 486, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 292, 450, 504, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [56, 292, 450, 506, 65031, 65097, 65175] 0 (.node [56, 292, 450, 504, 65097, 65175] 0 .leaf .leaf) (.node [56, 292, 450, 506, 65031, 65097, 65243] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRLRR_ok : bank5RRLRR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RRLR : Cache := .node [56, 256, 292, 466, 65031, 65097, 65511] 86339 bank5RRLRL bank5RRLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRLR_ok : bank5RRLR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RRLRL_ok bank5RRLRR_ok
def bank5RRL : Cache := .node [56, 146, 484, 504, 508, 65031, 65097] 86339 bank5RRLL bank5RRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRL_ok : bank5RRL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RRLL_ok bank5RRLR_ok
def bank5RRRLL : Cache := (.node [56, 292, 466, 65031, 65097, 65319, 65487] 86339 (.node [56, 292, 466, 65025, 65031, 65097, 65479] 86339 (.node [56, 292, 466, 484, 65031, 65097, 65101] 86339 (.node [56, 292, 450, 65097, 65175] 0 (.node [56, 292, 450, 65031, 65097, 65243] 86339 (.node [56, 292, 450, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 292, 466, 470, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 292, 466, 502, 65031, 65097, 65511] 86339 (.node [56, 292, 466, 486, 65031, 65097] 86339 (.node [56, 292, 466, 484, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 292, 466, 506, 65031, 65097, 65511] 0 .leaf .leaf))) (.node [56, 292, 466, 65031, 65097, 65145, 65511] 86339 (.node [56, 292, 466, 65031, 65089, 65097, 65511] 86339 (.node [56, 292, 466, 65031, 65087, 65097, 65511] 86339 (.node [56, 292, 466, 65025, 65031, 65097, 65511] 86339 .leaf .leaf) .leaf) (.node [56, 292, 466, 65031, 65097, 65103, 65511] 86339 .leaf .leaf)) (.node [56, 292, 466, 65031, 65097, 65243, 65511] 86339 (.node [56, 292, 466, 65031, 65097, 65175, 65511] 0 .leaf .leaf) (.node [56, 292, 466, 65031, 65097, 65287, 65479] 86339 .leaf .leaf)))) (.node [56, 292, 466, 65031, 65097, 65463, 65511] 86339 (.node [56, 292, 466, 65031, 65097, 65389, 65511] 86339 (.node [56, 292, 466, 65031, 65097, 65343, 65479] 86339 (.node [56, 292, 466, 65031, 65097, 65319, 65519] 86339 (.node [56, 292, 466, 65031, 65097, 65319, 65511] 86339 .leaf .leaf) .leaf) (.node [56, 292, 466, 65031, 65097, 65343, 65511] 86339 .leaf .leaf)) (.node [56, 292, 466, 65031, 65097, 65391, 65511] 86339 (.node [56, 292, 466, 65031, 65097, 65391, 65479] 86339 .leaf .leaf) (.node [56, 292, 466, 65031, 65097, 65463, 65479] 86339 .leaf .leaf))) (.node [56, 292, 466, 65031, 65097, 65511] 86339 (.node [56, 292, 466, 65031, 65097, 65495, 65511] 0 (.node [56, 292, 466, 65031, 65097, 65479, 65527] 86339 (.node [56, 292, 466, 65031, 65097, 65479, 65511] 86339 .leaf .leaf) .leaf) (.node [56, 292, 466, 65031, 65097, 65499, 65511] 86339 .leaf .leaf)) (.node [56, 292, 466, 65031, 65097, 65511, 65527] 86339 (.node [56, 292, 466, 65031, 65097, 65511, 65519] 86339 .leaf .leaf) (.node [56, 292, 466, 65031, 65097, 65519] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRRLL_ok : bank5RRRLL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RRRLR : Cache := (.node [56, 316, 466, 65031, 65097, 65511] 99651 (.node [56, 292, 506, 65031, 65097, 65243, 65479] 86339 (.node [56, 292, 466, 65097, 65175, 65511] 0 (.node [56, 292, 466, 65097, 65175, 65319, 65479] 95555 (.node [56, 292, 466, 65097, 65103, 65319, 65511] 86339 (.node [56, 292, 466, 65097, 65103, 65319, 65479] 86339 .leaf .leaf) .leaf) (.node [56, 292, 466, 65097, 65175, 65319, 65511] 0 .leaf .leaf)) (.node [56, 292, 504, 506, 65097, 65175, 65479] 0 (.node [56, 292, 480, 498, 65031, 65097, 65243] 86339 (.node [56, 292, 480, 498, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 292, 506, 65031, 65097, 65175, 65479] 0 .leaf .leaf))) (.node [56, 316, 448, 466, 65031, 65097, 65319] 86339 (.node [56, 294, 316, 448, 466, 65031, 65097] 86339 (.node [56, 292, 506, 65097, 65175, 65479] 0 (.node [56, 292, 506, 65031, 65097, 65479, 65495] 0 .leaf .leaf) .leaf) (.node [56, 294, 316, 448, 65031, 65097, 65243] 86339 .leaf .leaf)) (.node [56, 316, 466, 65031, 65097, 65319, 65479] 95555 (.node [56, 316, 448, 466, 65031, 65097, 65511] 86339 .leaf .leaf) (.node [56, 316, 466, 65031, 65097, 65319, 65511] 99651 .leaf .leaf)))) (.node [56, 466, 65031, 65097, 65389, 65511] 86339 (.node [56, 466, 484, 65031, 65097, 65101] 86339 (.node [56, 448, 466, 65101, 65319] 0 (.node [56, 448, 466, 65097, 65101, 65319] 86339 (.node [56, 448, 466, 484, 65031, 65101] 86339 .leaf .leaf) .leaf) (.node [56, 466, 470, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 466, 65031, 65097, 65319, 65389, 65479] 86339 (.node [56, 466, 484, 65031, 65101] 0 .leaf .leaf) (.node [56, 466, 65031, 65097, 65319, 65389, 65511] 86339 .leaf .leaf))) (.node [60, 146, 186, 448, 484, 65031, 65097] 86339 (.node [60, 146, 178, 292, 448, 65031, 65097] 86339 (.node [58, 146, 292, 504, 65031, 65097, 65479] 86339 (.node [58, 146, 292, 450, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [60, 146, 186, 292, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [60, 146, 288, 448, 65031, 65097] 86339 (.node [60, 146, 288, 448, 504, 65031, 65097] 86339 .leaf .leaf) (.node [60, 146, 292, 448, 504, 65031, 65101] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRRLR_ok : bank5RRRLR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RRRL : Cache := .node [56, 292, 466, 65087, 65097, 65319, 65479] 86339 bank5RRRLL bank5RRRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRRL_ok : bank5RRRL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RRRLL_ok bank5RRRLR_ok
def bank5RRRRL : Cache := (.node [146, 288, 316, 504, 65031, 65097, 65479] 0 (.node [146, 178, 316, 448, 65031, 65097, 65389] 86339 (.node [60, 146, 484, 504, 65031, 65097] 86339 (.node [60, 146, 292, 504, 65031, 65097, 65479] 86339 (.node [60, 146, 292, 484, 504, 65031, 65097] 86339 (.node [60, 146, 292, 452, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [60, 146, 448, 504, 65031, 65097, 65319] 86339 .leaf .leaf)) (.node [146, 178, 316, 448, 484, 65031, 65097] 86339 (.node [144, 146, 292, 504, 65087, 65097, 65479] 86323 (.node [130, 146, 292, 504, 65087, 65097, 65479] 86339 .leaf .leaf) .leaf) (.node [146, 178, 316, 448, 65031, 65097, 65319] 0 .leaf .leaf))) (.node [146, 186, 316, 448, 65031, 65097, 65319] 0 (.node [146, 186, 292, 504, 65087, 65097, 65479] 86339 (.node [146, 186, 292, 448, 65031, 65113] 0 (.node [146, 186, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [146, 186, 294, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [146, 260, 292, 504, 65087, 65097, 65479] 86337 (.node [146, 186, 316, 448, 65031, 65097, 65511] 0 .leaf .leaf) (.node [146, 288, 292, 504, 65087, 65097, 65479] 86339 .leaf .leaf)))) (.node [146, 292, 316, 480, 498, 65031, 65097] 0 (.node [146, 292, 316, 448, 65031, 65097, 65275] 86337 (.node [146, 292, 316, 448, 504, 65031, 65097] 86339 (.node [146, 292, 316, 448, 498, 65031, 65097] 86339 (.node [146, 292, 312, 504, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf) (.node [146, 292, 316, 448, 504, 65031, 65101] 86339 .leaf .leaf)) (.node [146, 292, 316, 450, 506, 65031, 65097] 0 (.node [146, 292, 316, 450, 504, 65031, 65097] 0 .leaf .leaf) (.node [146, 292, 316, 452, 504, 65031, 65097] 86339 .leaf .leaf))) (.node [146, 292, 316, 504, 65031, 65097, 65511] 0 (.node [146, 292, 316, 480, 65031, 65097, 65511] 0 (.node [146, 292, 316, 480, 65031, 65097, 65479] 0 (.node [146, 292, 316, 480, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [146, 292, 316, 504, 65031, 65097, 65479] 86339 .leaf .leaf)) (.node [146, 292, 316, 504, 65097, 65175, 65479] 0 (.node [146, 292, 316, 504, 65087, 65097, 65479] 86339 .leaf .leaf) (.node [146, 292, 316, 506, 65031, 65097, 65479] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRRRL_ok : bank5RRRRL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RRRRR : Cache := (.node [146, 316, 448, 65031, 65097, 65145, 65319] 86305 (.node [146, 292, 504, 65087, 65097, 65479, 65495] 86339 (.node [146, 292, 504, 65031, 65087, 65097, 65511] 86339 (.node [146, 292, 504, 506, 65087, 65097, 65479] 86339 (.node [146, 292, 452, 504, 65031, 65087, 65097] 86337 (.node [146, 292, 450, 504, 65031, 65087, 65097] 86339 .leaf .leaf) .leaf) (.node [146, 292, 504, 508, 65087, 65097, 65479] 86339 .leaf .leaf)) (.node [146, 292, 504, 65087, 65097, 65175, 65479] 86339 (.node [146, 292, 504, 65031, 65097, 65343, 65511] 86339 (.node [146, 292, 504, 65031, 65097, 65343, 65479] 86339 .leaf .leaf) .leaf) (.node [146, 292, 504, 65087, 65097, 65319, 65479] 86339 .leaf .leaf))) (.node [146, 316, 448, 480, 65031, 65097] 86339 (.node [146, 294, 316, 448, 65031, 65097, 65145] 86339 (.node [146, 294, 316, 448, 504, 65031, 65097] 86339 (.node [146, 292, 504, 65087, 65097, 65479, 65511] 86339 .leaf .leaf) .leaf) (.node [146, 316, 448, 480, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [146, 316, 448, 504, 65031, 65097, 65319] 86339 (.node [146, 316, 448, 484, 65031, 65097, 65129] 86339 .leaf .leaf) (.node [146, 316, 448, 504, 65031, 65097, 65511] 86339 .leaf .leaf)))) (.node [146, 316, 504, 65031, 65097, 65319, 65511] 0 (.node [146, 316, 480, 65031, 65097, 65175] 0 (.node [146, 316, 480, 498, 65031, 65097] 0 (.node [146, 316, 480, 484, 65031, 65097] 0 (.node [146, 316, 448, 65031, 65097, 65145, 65511] 86305 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65097] 0 .leaf .leaf)) (.node [146, 316, 480, 65031, 65097, 65511] 0 (.node [146, 316, 480, 65031, 65097, 65479] 0 .leaf .leaf) (.node [146, 316, 504, 65031, 65097, 65319, 65479] 0 .leaf .leaf))) (.node [178, 292, 316, 448, 65031, 65097, 65243] 86339 (.node [178, 292, 316, 448, 466, 65031, 65097] 86339 (.node [146, 316, 504, 65031, 65097, 65511] 0 (.node [146, 316, 504, 65031, 65097, 65479, 65511] 0 .leaf .leaf) .leaf) (.node [178, 292, 316, 448, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [186, 292, 448, 65031, 65113] 0 (.node [186, 292, 316, 448, 65097, 65175, 65479] 0 .leaf .leaf) (.node [186, 292, 448, 65097, 65145, 65175, 65479] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRRRR_ok : bank5RRRRR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RRRR : Cache := .node [146, 292, 448, 504, 65031, 65087, 65101] 86337 bank5RRRRL bank5RRRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRRR_ok : bank5RRRR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RRRRL_ok bank5RRRRR_ok
def bank5RRR : Cache := .node [60, 146, 292, 448, 506, 65031, 65097] 86339 bank5RRRL bank5RRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRR_ok : bank5RRR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RRRL_ok bank5RRRR_ok
def bank5RR : Cache := .node [56, 292, 450, 506, 65097, 65175] 0 bank5RRL bank5RRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RR_ok : bank5RR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RRL_ok bank5RRR_ok
def bank5R : Cache := .node [56, 146, 448, 484, 65031, 65101, 65389] 86339 bank5RL bank5RR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5R_ok : bank5R.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RL_ok bank5RR_ok
def bank5 : Cache := .node [56, 146, 178, 292, 448, 65031, 65097] 86339 bank5L bank5R
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5_ok : bank5.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5L_ok bank5R_ok
theorem safe5 : knownSafe T 5 bank5 := safe_layer T ps (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ safe4 bank5_ok
def bank6LLLL : Cache := (.node [2, 56, 292, 448, 466, 65097, 65175] 0 (.node [2, 56, 146, 292, 448, 65031, 65097, 65391] 86339 (.node [2, 56, 146, 178, 292, 448, 65031, 65097] 86339 (.node [2, 4, 56, 146, 448, 484, 65031, 65097] 0 (.node [2, 4, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [2, 4, 56, 146, 448, 65097, 65319] 91441 .leaf .leaf)) (.node [2, 56, 146, 292, 448, 65031, 65097] 86339 (.node [2, 56, 146, 292, 294, 448, 65031, 65097] 86339 .leaf .leaf) (.node [2, 56, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf))) (.node [2, 56, 146, 292, 450, 504, 65031, 65097] 0 (.node [2, 56, 146, 292, 448, 65031, 65097, 65511] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf) (.node [2, 56, 146, 292, 450, 486, 65031, 65097] 0 .leaf .leaf)) (.node [2, 56, 146, 292, 504, 65031, 65097, 65479] 0 (.node [2, 56, 146, 292, 450, 65031, 65097] 0 .leaf .leaf) .leaf))) (.node [4, 32, 56, 146, 292, 448, 65031, 65097] 90433 (.node [4, 8, 56, 146, 448, 65097, 65319] 86337 (.node [4, 8, 56, 146, 292, 448, 65031, 65097] 86337 (.node [2, 56, 292, 448, 65097, 65175] 0 .leaf .leaf) (.node [4, 8, 56, 146, 448, 484, 65031, 65097] 86337 .leaf .leaf)) (.node [4, 16, 56, 146, 448, 484, 65031, 65097] 0 (.node [4, 16, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [4, 16, 56, 146, 448, 65097, 65319] 91441 .leaf .leaf))) (.node [4, 32, 56, 146, 448, 65097, 65319] 0 (.node [4, 32, 56, 146, 448, 504, 65031, 65097] 0 (.node [4, 32, 56, 146, 448, 484, 65031, 65097] 0 .leaf .leaf) (.node [4, 32, 56, 146, 448, 65031, 65097] 0 .leaf .leaf)) (.node [4, 56, 60, 146, 448, 484, 65031, 65097] 86339 (.node [4, 56, 60, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LLLL_ok : bank6LLLL.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6LLLR : Cache := (.node [4, 56, 146, 186, 448, 65097, 65319] 0 (.node [4, 56, 144, 146, 292, 448, 65031, 65097] 0 (.node [4, 56, 72, 146, 292, 448, 65031, 65097] 86337 (.node [4, 56, 64, 146, 448, 484, 65031, 65097] 86337 (.node [4, 56, 64, 146, 292, 448, 65031, 65097] 86337 .leaf .leaf) (.node [4, 56, 64, 146, 448, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 128, 146, 448, 484, 65031, 65097] 86337 (.node [4, 56, 128, 146, 292, 448, 65031, 65097] 86337 .leaf .leaf) (.node [4, 56, 128, 146, 448, 65097, 65319] 86337 .leaf .leaf))) (.node [4, 56, 146, 178, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 150, 448, 484, 65031, 65097] 86339 (.node [4, 56, 146, 150, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 146, 150, 448, 65097, 65319] 91441 .leaf .leaf)) (.node [4, 56, 146, 186, 448, 484, 65031, 65097] 0 (.node [4, 56, 146, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf))) (.node [4, 56, 146, 288, 448, 65031, 65097] 0 (.node [4, 56, 146, 256, 448, 65097, 65319] 86337 (.node [4, 56, 146, 256, 292, 484, 65031, 65097] 86339 (.node [4, 56, 146, 256, 292, 448, 65031, 65097] 86337 .leaf .leaf) (.node [4, 56, 146, 256, 448, 484, 65031, 65097] 86337 .leaf .leaf)) (.node [4, 56, 146, 288, 292, 448, 65031, 65097] 90433 (.node [4, 56, 146, 256, 484, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 146, 288, 448, 504, 65031, 65097] 0 .leaf .leaf))) (.node [4, 56, 146, 292, 448, 452, 65031, 65097] 86337 (.node [4, 56, 146, 292, 316, 448, 65031, 65097] 86339 (.node [4, 56, 146, 292, 294, 448, 65031, 65097] 0 .leaf .leaf) (.node [4, 56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [4, 56, 146, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LLLR_ok : bank6LLLR.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6LLL : Cache := .node [4, 56, 60, 146, 448, 65097, 65319] 0 bank6LLLL bank6LLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LLL_ok : bank6LLL.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6LLLL_ok bank6LLLR_ok
def bank6LLRL : Cache := (.node [4, 56, 146, 292, 448, 65031, 65097, 65175] 86339 (.node [4, 56, 146, 292, 448, 506, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 504, 65031, 65097] 86339 (.node [4, 56, 146, 292, 448, 484, 65097, 65319] 0 (.node [4, 56, 146, 292, 448, 484, 65031, 65481] 86339 .leaf .leaf) (.node [4, 56, 146, 292, 448, 502, 65031, 65097] 86339 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 504, 65031, 65481] 86339 (.node [4, 56, 146, 292, 448, 504, 65031, 65101] 0 .leaf .leaf) (.node [4, 56, 146, 292, 448, 504, 65097, 65319] 0 .leaf .leaf))) (.node [4, 56, 146, 292, 448, 65031, 65097, 65101] 86339 (.node [4, 56, 146, 292, 448, 65025, 65031, 65097] 86339 (.node [4, 56, 146, 292, 448, 508, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 146, 292, 448, 65031, 65087, 65097] 86337 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 65031, 65097, 65145] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf) .leaf))) (.node [4, 56, 146, 292, 448, 65031, 65097, 65517] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65391] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65319] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65243] 86339 .leaf .leaf) (.node [4, 56, 146, 292, 448, 65031, 65097, 65389] 86339 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 65031, 65097, 65481] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf) (.node [4, 56, 146, 292, 448, 65031, 65097, 65511] 0 .leaf .leaf))) (.node [4, 56, 146, 292, 448, 65097, 65319] 0 (.node [4, 56, 146, 292, 448, 65031, 65101] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65529] 86339 .leaf .leaf) (.node [4, 56, 146, 292, 448, 65031, 65481] 86339 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 65097, 65319, 65479] 0 (.node [4, 56, 146, 292, 448, 65097, 65319, 65391] 0 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LLRL_ok : bank6LLRL.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6LLRR : Cache := (.node [4, 56, 146, 448, 484, 504, 65031, 65097] 86339 (.node [4, 56, 146, 316, 448, 484, 65031, 65097] 86339 (.node [4, 56, 146, 292, 484, 65031, 65097, 65481] 86339 (.node [4, 56, 146, 292, 466, 484, 65031, 65097] 0 (.node [4, 56, 146, 292, 452, 504, 65031, 65097] 0 .leaf .leaf) (.node [4, 56, 146, 292, 484, 504, 65031, 65097] 0 .leaf .leaf)) (.node [4, 56, 146, 292, 504, 65031, 65097, 65479] 0 (.node [4, 56, 146, 292, 484, 65031, 65481] 0 .leaf .leaf) (.node [4, 56, 146, 294, 448, 65031, 65097] 0 .leaf .leaf))) (.node [4, 56, 146, 448, 466, 484, 65031, 65097] 86339 (.node [4, 56, 146, 448, 452, 484, 65031, 65097] 86337 (.node [4, 56, 146, 438, 448, 484, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 146, 448, 452, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 484, 502, 65031, 65097] 86339 (.node [4, 56, 146, 448, 466, 65097, 65319] 0 .leaf .leaf) .leaf))) (.node [4, 56, 146, 448, 484, 65031, 65097, 65145] 86339 (.node [4, 56, 146, 448, 484, 65031, 65097] 86339 (.node [4, 56, 146, 448, 484, 65025, 65031, 65097] 86339 (.node [4, 56, 146, 448, 484, 508, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 146, 448, 484, 65031, 65087, 65097] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 484, 65031, 65097, 65103] 86339 (.node [4, 56, 146, 448, 484, 65031, 65097, 65101] 86339 .leaf .leaf) .leaf)) (.node [4, 56, 146, 448, 484, 65031, 65097, 65389] 86339 (.node [4, 56, 146, 448, 484, 65031, 65097, 65243] 86339 (.node [4, 56, 146, 448, 484, 65031, 65097, 65175] 86339 .leaf .leaf) (.node [4, 56, 146, 448, 484, 65031, 65097, 65319] 0 .leaf .leaf)) (.node [4, 56, 146, 448, 484, 65031, 65097, 65481] 86339 (.node [4, 56, 146, 448, 484, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LLRR_ok : bank6LLRR.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6LLR : Cache := .node [4, 56, 146, 292, 448, 65097, 65319, 65511] 0 bank6LLRL bank6LLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LLR_ok : bank6LLR.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6LLRL_ok bank6LLRR_ok
def bank6LL : Cache := .node [4, 56, 146, 292, 448, 484, 65031, 65101] 0 bank6LLL bank6LLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LL_ok : bank6LL.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6LLL_ok bank6LLR_ok
def bank6LRLL : Cache := (.node [4, 56, 146, 448, 65097, 65243, 65319] 0 (.node [4, 56, 146, 448, 65031, 65097, 65319] 0 (.node [4, 56, 146, 448, 484, 65097, 65319] 0 (.node [4, 56, 146, 448, 484, 65031, 65101] 0 (.node [4, 56, 146, 448, 484, 65031, 65097, 65517] 86339 .leaf .leaf) (.node [4, 56, 146, 448, 484, 65031, 65481] 86339 .leaf .leaf)) (.node [4, 56, 146, 448, 504, 65097, 65319] 0 (.node [4, 56, 146, 448, 504, 65031, 65097, 65319] 0 .leaf .leaf) (.node [4, 56, 146, 448, 65025, 65097, 65319] 86339 .leaf .leaf))) (.node [4, 56, 146, 448, 65031, 65097, 65511] 0 (.node [4, 56, 146, 448, 65031, 65097, 65319, 65479] 0 (.node [4, 56, 146, 448, 65031, 65097, 65319, 65391] 91441 .leaf .leaf) (.node [4, 56, 146, 448, 65031, 65097, 65319, 65511] 0 .leaf .leaf)) (.node [4, 56, 146, 448, 65097, 65145, 65319] 91441 (.node [4, 56, 146, 448, 65097, 65101, 65319] 0 .leaf .leaf) .leaf))) (.node [4, 56, 146, 448, 65101, 65319] 0 (.node [4, 56, 146, 448, 65097, 65319, 65463] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65343] 86337 (.node [4, 56, 146, 448, 65097, 65319] 0 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65319, 65391] 91441 .leaf .leaf)) (.node [4, 56, 146, 448, 65097, 65319, 65481] 86339 (.node [4, 56, 146, 448, 65097, 65319, 65479] 0 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65319, 65511] 0 .leaf .leaf))) (.node [4, 56, 146, 484, 65031, 65481] 0 (.node [4, 56, 146, 484, 504, 65031, 65097] 0 (.node [4, 56, 146, 466, 484, 65031, 65097] 0 .leaf .leaf) (.node [4, 56, 146, 484, 65031, 65097, 65481] 86339 .leaf .leaf)) (.node [4, 56, 292, 448, 466, 504, 65031, 65097] 86339 (.node [4, 56, 292, 448, 466, 484, 65031, 65097] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LRLL_ok : bank6LRLL.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6LRLR : Cache := (.node [8, 56, 146, 292, 504, 65031, 65097, 65479] 86339 (.node [6, 56, 146, 292, 294, 448, 65031, 65097] 86339 (.node [4, 56, 466, 484, 65031, 65097] 0 (.node [4, 56, 448, 466, 484, 65031, 65097] 86339 (.node [4, 56, 292, 466, 484, 65031, 65097] 0 .leaf .leaf) (.node [4, 56, 448, 466, 65097, 65319] 0 .leaf .leaf)) (.node [4, 146, 292, 316, 448, 504, 65031, 65097] 86339 (.node [4, 60, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf) (.node [4, 146, 292, 448, 504, 65031, 65087, 65097] 86337 .leaf .leaf))) (.node [8, 56, 146, 292, 448, 65031, 65097, 65319] 86339 (.node [8, 56, 146, 178, 292, 448, 65031, 65097] 86339 (.node [6, 56, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [8, 56, 146, 292, 294, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [8, 56, 146, 292, 448, 65031, 65097, 65511] 86339 (.node [8, 56, 146, 292, 448, 65031, 65097, 65391] 86339 .leaf .leaf) .leaf))) (.node [32, 56, 146, 178, 292, 448, 65031, 65097] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097, 65391] 86323 (.node [16, 56, 146, 292, 294, 448, 65031, 65097] 0 (.node [16, 56, 146, 178, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [16, 56, 146, 292, 448, 65031, 65097, 65319] 0 .leaf .leaf)) (.node [16, 56, 146, 292, 504, 65031, 65097, 65479] 0 (.node [16, 56, 146, 292, 448, 65031, 65097, 65511] 0 .leaf .leaf) (.node [16, 56, 178, 292, 448, 65031, 65097] 0 .leaf .leaf))) (.node [32, 56, 146, 292, 448, 65031, 65097, 65391] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097] 86339 (.node [32, 56, 146, 292, 294, 448, 65031, 65097] 86339 .leaf .leaf) (.node [32, 56, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf)) (.node [32, 56, 146, 292, 448, 65031, 65097, 65511] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LRLR_ok : bank6LRLR.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6LRL : Cache := .node [4, 56, 292, 448, 466, 65031, 65097] 86339 bank6LRLL bank6LRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LRL_ok : bank6LRL.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6LRLL_ok bank6LRLR_ok
def bank6LRRL : Cache := (.node [56, 64, 146, 178, 292, 448, 65031, 65097] 86339 (.node [40, 56, 146, 292, 448, 65031, 65097, 65391] 86339 (.node [32, 146, 316, 448, 484, 65031, 65097] 0 (.node [32, 56, 146, 292, 480, 65031, 65097, 65479] 0 (.node [32, 56, 146, 292, 480, 65031, 65097] 0 .leaf .leaf) (.node [32, 56, 146, 292, 504, 65031, 65097, 65479] 0 .leaf .leaf)) (.node [40, 56, 146, 292, 448, 65031, 65097] 86339 (.node [32, 146, 316, 448, 65031, 65097] 0 .leaf .leaf) (.node [40, 56, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf))) (.node [56, 60, 146, 292, 448, 504, 65031, 65097] 86339 (.node [48, 56, 146, 292, 448, 65031, 65097] 86339 (.node [48, 56, 146, 178, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 60, 146, 292, 448, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 60, 146, 448, 484, 65031, 65097] 86339 (.node [56, 60, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 128, 146, 292, 448, 65031, 65097] 86339 (.node [56, 64, 146, 292, 448, 65031, 65097, 65511] 86339 (.node [56, 64, 146, 292, 448, 65031, 65097, 65319] 86339 (.node [56, 64, 146, 292, 294, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 64, 146, 292, 448, 65031, 65097, 65391] 86323 .leaf .leaf)) (.node [56, 128, 146, 178, 292, 448, 65031, 65097] 86339 (.node [56, 72, 146, 292, 504, 65031, 65097, 65479] 86339 .leaf .leaf) (.node [56, 128, 146, 292, 294, 448, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 130, 146, 292, 448, 65031, 65097] 86339 (.node [56, 128, 146, 292, 448, 65031, 65097, 65391] 86323 (.node [56, 128, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [56, 128, 146, 292, 448, 65031, 65097, 65511] 86339 .leaf .leaf)) (.node [56, 130, 146, 292, 448, 65031, 65097, 65511] 86339 (.node [56, 130, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LRRL_ok : bank6LRRL.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6LRRR : Cache := (.node [56, 146, 178, 292, 448, 65031, 65087, 65097] 86339 (.node [56, 146, 178, 292, 316, 448, 65031, 65097] 0 (.node [56, 146, 150, 292, 448, 65031, 65097] 86339 (.node [56, 146, 150, 292, 448, 484, 65031, 65097] 86339 (.node [56, 144, 146, 292, 504, 65031, 65097, 65479] 0 .leaf .leaf) (.node [56, 146, 150, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 178, 186, 292, 448, 65031, 65097] 86339 (.node [56, 146, 150, 448, 484, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 178, 256, 292, 448, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 178, 292, 448, 498, 65031, 65097] 86339 (.node [56, 146, 178, 292, 448, 466, 65031, 65097] 86339 (.node [56, 146, 178, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 178, 292, 448, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 178, 292, 448, 65025, 65031, 65097] 86339 (.node [56, 146, 178, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 178, 292, 448, 65031, 65097, 65319] 0 (.node [56, 146, 178, 292, 448, 65031, 65097, 65207] 86339 (.node [56, 146, 178, 292, 448, 65031, 65097, 65145] 86339 (.node [56, 146, 178, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf) (.node [56, 146, 178, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [56, 146, 178, 292, 448, 65031, 65097, 65275] 86339 (.node [56, 146, 178, 292, 448, 65031, 65097, 65243] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 178, 292, 448, 65031, 65481] 86339 (.node [56, 146, 178, 292, 448, 65031, 65097, 65479] 86339 (.node [56, 146, 178, 292, 448, 65031, 65097, 65389] 86339 .leaf .leaf) (.node [56, 146, 178, 292, 448, 65031, 65097, 65481] 86339 .leaf .leaf)) (.node [56, 146, 178, 448, 65031, 65097, 65389] 86339 (.node [56, 146, 178, 448, 484, 65031, 65097] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LRRR_ok : bank6LRRR.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6LRR : Cache := .node [56, 130, 146, 292, 504, 65031, 65097, 65479] 0 bank6LRRL bank6LRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LRR_ok : bank6LRR.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6LRRL_ok bank6LRRR_ok
def bank6LR : Cache := .node [32, 56, 146, 292, 480, 498, 65031, 65097] 0 bank6LRL bank6LRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LR_ok : bank6LR.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6LRL_ok bank6LRR_ok
def bank6L : Cache := .node [4, 56, 146, 448, 484, 65031, 65097, 65511] 0 bank6LL bank6LR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6L_ok : bank6L.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6LL_ok bank6LR_ok
def bank6RLLL : Cache := (.node [56, 146, 260, 448, 65031, 65097, 65319] 0 (.node [56, 146, 256, 292, 448, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097, 65511] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65319] 0 (.node [56, 146, 186, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 186, 292, 448, 65031, 65097, 65391] 0 .leaf .leaf)) (.node [56, 146, 186, 292, 504, 65031, 65097, 65479] 0 (.node [56, 146, 186, 292, 448, 65097, 65175, 65479] 0 .leaf .leaf) (.node [56, 146, 256, 292, 294, 448, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 256, 292, 448, 65031, 65097, 65511] 86339 (.node [56, 146, 256, 292, 448, 65031, 65097, 65391] 86323 (.node [56, 146, 256, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [56, 146, 256, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf)) (.node [56, 146, 260, 292, 504, 65031, 65097, 65479] 0 (.node [56, 146, 260, 292, 448, 65031, 65097, 65319] 0 .leaf .leaf) .leaf))) (.node [56, 146, 292, 294, 448, 486, 65031, 65097] 86339 (.node [56, 146, 292, 294, 318, 448, 65031, 65097] 86339 (.node [56, 146, 288, 292, 504, 65031, 65097, 65479] 0 (.node [56, 146, 260, 448, 65031, 65097, 65319, 65479] 0 .leaf .leaf) (.node [56, 146, 292, 294, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 294, 448, 466, 65031, 65097] 86339 (.node [56, 146, 292, 294, 438, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 294, 448, 484, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 294, 448, 65031, 65097, 65103] 86339 (.node [56, 146, 292, 294, 448, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 294, 448, 504, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 294, 448, 65031, 65087, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 294, 448, 65031, 65097, 65175] 0 (.node [56, 146, 292, 294, 448, 65031, 65097, 65145] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RLLL_ok : bank6RLLL.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6RLLR : Cache := (.node [56, 146, 292, 320, 448, 65031, 65097, 65391] 86323 (.node [56, 146, 292, 316, 448, 65031, 65097, 65319] 0 (.node [56, 146, 292, 294, 448, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 294, 448, 65031, 65097, 65389] 86339 (.node [56, 146, 292, 294, 448, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [56, 146, 292, 294, 448, 65031, 65097, 65391] 86339 .leaf .leaf)) (.node [56, 146, 292, 294, 448, 65031, 65481] 86339 (.node [56, 146, 292, 294, 448, 65031, 65097, 65481] 86339 .leaf .leaf) (.node [56, 146, 292, 294, 448, 65097, 65175] 0 .leaf .leaf))) (.node [56, 146, 292, 318, 448, 65031, 65097] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097, 65511] 0 (.node [56, 146, 292, 316, 448, 65031, 65097, 65391] 0 .leaf .leaf) (.node [56, 146, 292, 316, 504, 65031, 65097, 65479] 0 .leaf .leaf)) (.node [56, 146, 292, 320, 448, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 320, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 452, 65031, 65097] 86339 (.node [56, 146, 292, 438, 448, 65031, 65097, 65511] 86339 (.node [56, 146, 292, 438, 448, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 438, 448, 65031, 65097, 65391] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 452, 484, 65031, 65097] 86339 (.node [56, 146, 292, 438, 504, 65031, 65097, 65479] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 452, 504, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 484, 65031, 65097, 65101] 86339 (.node [56, 146, 292, 448, 466, 65031, 65097, 65391] 86339 (.node [56, 146, 292, 448, 466, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 466, 65031, 65097, 65511] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 484, 65031, 65097, 65391] 86339 (.node [56, 146, 292, 448, 484, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RLLR_ok : bank6RLLR.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6RLL : Cache := .node [56, 146, 292, 294, 448, 65031, 65097, 65243] 86339 bank6RLLL bank6RLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RLL_ok : bank6RLL.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6RLLL_ok bank6RLLR_ok
def bank6RLRL : Cache := (.node [56, 146, 292, 448, 65025, 65031, 65097, 65391] 86323 (.node [56, 146, 292, 448, 504, 65031, 65097, 65391] 86339 (.node [56, 146, 292, 448, 504, 508, 65031, 65097] 86339 (.node [56, 146, 292, 448, 486, 65031, 65097] 86339 (.node [56, 146, 292, 448, 484, 65031, 65101] 0 .leaf .leaf) (.node [56, 146, 292, 448, 498, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 504, 65031, 65097, 65101] 86339 (.node [56, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 504, 65031, 65097, 65319] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 508, 65031, 65097] 86339 (.node [56, 146, 292, 448, 504, 65031, 65097, 65511] 86339 (.node [56, 146, 292, 448, 504, 65031, 65097, 65479] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 504, 65031, 65101] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65025, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 448, 65025, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65089, 65097, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65097, 65391] 86323 (.node [56, 146, 292, 448, 65025, 65031, 65097, 65511] 86339 (.node [56, 146, 292, 448, 65025, 65031, 65097, 65479] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65087, 65097, 65319] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65089, 65097] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65097, 65511] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65089, 65097, 65319] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65391] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65101] 86339 (.node [56, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65319] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65145, 65319] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65511] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RLRL_ok : bank6RLRL.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6RLRR : Cache := (.node [56, 146, 292, 448, 65031, 65097, 65319, 65389] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65243, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65511] 0 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65319] 0 (.node [56, 146, 292, 448, 65031, 65097, 65145, 65511] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65391] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65243, 65319] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65207] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65243, 65391] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65287, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65287] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65275] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65287, 65319] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65343] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65495] 0 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65407] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65391] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65463] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65487] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65481] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65343] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65519] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65511] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65527] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65343, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65343, 65391] 86323 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RLRR_ok : bank6RLRR.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6RLR : Cache := .node [56, 146, 292, 448, 65031, 65097, 65145, 65391] 86339 bank6RLRL bank6RLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RLR_ok : bank6RLR.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6RLRL_ok bank6RLRR_ok
def bank6RL : Cache := .node [56, 146, 292, 448, 484, 65031, 65097, 65511] 86339 bank6RLL bank6RLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RL_ok : bank6RL.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6RLL_ok bank6RLR_ok
def bank6RRLL : Cache := (.node [56, 146, 292, 448, 65031, 65097, 65479, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65391, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65391, 65407] 86323 (.node [56, 146, 292, 448, 65031, 65097, 65389, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65389, 65391] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65391] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65391, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65391, 65463] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65391, 65481] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65463, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65407] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65391, 65519] 86323 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65463] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65463, 65511] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65113] 0 (.node [56, 146, 292, 448, 65031, 65097, 65511, 65527] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65481, 65511] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65511, 65519] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65527] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65519] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65101] 0 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65319, 65481, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65319, 65479, 65481] 86339 (.node [56, 146, 292, 448, 65031, 65319, 65391, 65481] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65319, 65481] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65481, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65391, 65481] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RRLL_ok : bank6RRLL.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6RRLR : Cache := (.node [56, 146, 292, 450, 65031, 65097] 0 (.node [56, 146, 292, 448, 65097, 65175, 65319, 65511] 0 (.node [56, 146, 292, 448, 65097, 65103, 65319, 65511] 86339 (.node [56, 146, 292, 448, 65097, 65103, 65319, 65391] 86339 (.node [56, 146, 292, 448, 65097, 65103, 65319] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65097, 65103, 65319, 65479] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65097, 65175, 65319, 65391] 0 (.node [56, 146, 292, 448, 65097, 65175, 65319] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65097, 65175, 65319, 65479] 0 .leaf .leaf))) (.node [56, 146, 292, 450, 486, 65031, 65097] 0 (.node [56, 146, 292, 448, 65097, 65175, 65479] 86339 (.node [56, 146, 292, 448, 65097, 65175, 65391] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65097, 65175, 65511] 0 .leaf .leaf)) (.node [56, 146, 292, 450, 506, 65031, 65097] 0 (.node [56, 146, 292, 450, 504, 65031, 65097] 0 .leaf .leaf) .leaf))) (.node [56, 146, 292, 480, 65031, 65097, 65479] 0 (.node [56, 146, 292, 466, 65031, 65097, 65511] 0 (.node [56, 146, 292, 466, 65031, 65097, 65319, 65479] 0 (.node [56, 146, 292, 452, 504, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 466, 65031, 65097, 65319, 65511] 0 .leaf .leaf)) (.node [56, 146, 292, 480, 65031, 65097] 0 (.node [56, 146, 292, 480, 498, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 504, 65025, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 504, 506, 65031, 65097, 65479] 0 (.node [56, 146, 292, 480, 65031, 65097, 65511] 0 .leaf .leaf) (.node [56, 146, 292, 504, 508, 65031, 65097, 65479] 0 .leaf .leaf)) (.node [56, 146, 292, 504, 65031, 65089, 65097, 65479] 86339 (.node [56, 146, 292, 504, 65031, 65087, 65097, 65479] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RRLR_ok : bank6RRLR.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6RRL : Cache := .node [56, 146, 292, 448, 65087, 65097, 65319, 65479] 86339 bank6RRLL bank6RRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RRL_ok : bank6RRL.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6RRLL_ok bank6RRLR_ok
def bank6RRRL : Cache := (.node [56, 146, 294, 316, 448, 65031, 65097] 0 (.node [56, 146, 292, 504, 65031, 65097, 65479, 65495] 0 (.node [56, 146, 292, 504, 65031, 65097, 65319, 65479] 0 (.node [56, 146, 292, 504, 65031, 65097, 65175, 65479] 0 (.node [56, 146, 292, 504, 65031, 65097, 65145, 65479] 86339 .leaf .leaf) (.node [56, 146, 292, 504, 65031, 65097, 65243, 65479] 86339 .leaf .leaf)) (.node [56, 146, 292, 504, 65031, 65097, 65389, 65479] 86339 (.node [56, 146, 292, 504, 65031, 65097, 65319, 65511] 0 .leaf .leaf) (.node [56, 146, 292, 504, 65031, 65097, 65479, 65487] 86339 .leaf .leaf))) (.node [56, 146, 292, 504, 65087, 65097, 65479] 86339 (.node [56, 146, 292, 504, 65031, 65097, 65479, 65529] 86339 (.node [56, 146, 292, 504, 65031, 65097, 65479, 65511] 0 .leaf .leaf) (.node [56, 146, 292, 504, 65031, 65097, 65511] 0 .leaf .leaf)) (.node [56, 146, 292, 506, 65031, 65097, 65479] 0 (.node [56, 146, 292, 504, 65097, 65175, 65479] 0 .leaf .leaf) .leaf))) (.node [56, 146, 448, 452, 484, 65031, 65097] 86339 (.node [56, 146, 316, 448, 65031, 65097, 65319, 65391] 0 (.node [56, 146, 294, 448, 65031, 65097, 65389] 86339 (.node [56, 146, 294, 448, 484, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 316, 448, 65031, 65097, 65319] 0 .leaf .leaf)) (.node [56, 146, 316, 448, 65031, 65097, 65319, 65511] 0 (.node [56, 146, 316, 448, 65031, 65097, 65319, 65479] 0 .leaf .leaf) (.node [56, 146, 316, 448, 65031, 65097, 65511] 0 .leaf .leaf))) (.node [56, 146, 448, 484, 65031, 65097, 65319, 65479] 86339 (.node [56, 146, 448, 484, 65031, 65097, 65319] 86339 (.node [56, 146, 448, 484, 65031, 65097, 65101] 86339 .leaf .leaf) (.node [56, 146, 448, 484, 65031, 65097, 65319, 65391] 86339 .leaf .leaf)) (.node [56, 146, 448, 484, 65031, 65097, 65391] 86339 (.node [56, 146, 448, 484, 65031, 65097, 65319, 65511] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RRRL_ok : bank6RRRL.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6RRRR : Cache := (.node [56, 292, 448, 466, 65031, 65097, 65319] 86339 (.node [56, 146, 448, 65101, 65319] 0 (.node [56, 146, 448, 65031, 65097, 65319, 65389, 65479] 86339 (.node [56, 146, 448, 65031, 65097, 65319, 65389] 86339 (.node [56, 146, 448, 484, 65031, 65101] 0 .leaf .leaf) (.node [56, 146, 448, 65031, 65097, 65319, 65389, 65391] 86339 .leaf .leaf)) (.node [56, 146, 448, 65031, 65097, 65389, 65511] 86339 (.node [56, 146, 448, 65031, 65097, 65319, 65389, 65511] 86339 .leaf .leaf) (.node [56, 146, 448, 65097, 65101, 65319] 0 .leaf .leaf))) (.node [56, 186, 292, 448, 65097, 65175, 65479] 0 (.node [56, 178, 292, 448, 65031, 65097, 65175] 0 (.node [56, 178, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) (.node [56, 178, 292, 448, 65031, 65097, 65243] 86339 .leaf .leaf)) (.node [56, 292, 294, 448, 65031, 65097, 65243] 86339 (.node [56, 292, 294, 448, 466, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 292, 466, 65031, 65097, 65319, 65511] 0 (.node [56, 292, 448, 466, 65031, 65097, 65391] 86339 (.node [56, 292, 448, 466, 65031, 65097, 65319, 65479] 86339 (.node [56, 292, 448, 466, 65031, 65097, 65319, 65391] 86339 .leaf .leaf) (.node [56, 292, 448, 466, 65031, 65097, 65319, 65511] 86339 .leaf .leaf)) (.node [56, 292, 466, 65031, 65097, 65319, 65479] 0 (.node [56, 292, 448, 466, 65031, 65097, 65511] 86339 .leaf .leaf) .leaf)) (.node [146, 292, 316, 504, 65031, 65097, 65479] 0 (.node [60, 146, 292, 448, 504, 65031, 65097] 86339 (.node [56, 292, 466, 65031, 65097, 65511] 0 .leaf .leaf) (.node [146, 178, 292, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [146, 292, 504, 65087, 65097, 65479] 86339 (.node [146, 292, 504, 65031, 65087, 65097, 65479] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RRRR_ok : bank6RRRR.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6RRR : Cache := .node [56, 146, 448, 484, 65031, 65097, 65511] 86339 bank6RRRL bank6RRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RRR_ok : bank6RRR.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6RRRL_ok bank6RRRR_ok
def bank6RR : Cache := .node [56, 146, 292, 504, 65031, 65097, 65103, 65479] 86339 bank6RRL bank6RRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RR_ok : bank6RR.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6RRL_ok bank6RRR_ok
def bank6R : Cache := .node [56, 146, 292, 448, 65031, 65097, 65343, 65511] 86339 bank6RL bank6RR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6R_ok : bank6R.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6RL_ok bank6RR_ok
def bank6 : Cache := .node [56, 146, 186, 292, 294, 448, 65031, 65097] 0 bank6L bank6R
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6_ok : bank6.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6L_ok bank6R_ok
theorem safe6 : knownSafe T 6 bank6 := safe_layer T ps (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ safe5 bank6_ok
def bank7 : Cache := (.node [56, 146, 292, 448, 65031, 65097] 86339 (.node [4, 56, 146, 448, 65097, 65319] 0 (.node [4, 56, 146, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 504, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 484, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [56, 146, 292, 294, 448, 65031, 65097] 0 (.node [56, 146, 178, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65391] 0 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65479] 0 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65391] 0 (.node [56, 146, 292, 448, 65031, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65511] 0 .leaf .leaf)) (.node [56, 146, 292, 504, 65031, 65097, 65479] 0 (.node [56, 146, 292, 448, 65031, 65097, 65511] 0 (.node [56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank7_ok : bank7.inspect (audit T ps 6 bank6)=true := by decide +kernel
theorem safe7 : knownSafe T 7 bank7 := safe_layer T ps (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 _ _ safe6 bank7_ok
theorem stockLower (R : List W) (d : Nat) (b : Cache) (hb : knownSafe T d b)
    (nod : R.Nodup) (no : R.sublists.any (candidate T ps d b)=false) : ¬build basicOps T.toFinset d R.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := R.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := nod.filter _
  have hr : live basicOps T.toFinset d ws.toFinset := he.symm ▸ hrun
  have go := candidate_live T ps (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) d b hb hnd hr
  have yes : R.sublists.any (candidate T ps d b)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  exact Bool.noConfusion (yes.symm.trans no)
structure Ticket where
  signal : List W
  left : Nat
  bound : ¬build basicOps T.toFinset left signal.toFinset
def sig0 : List W := [2, 65031, 56, 65097, 146, 292, 450, 486]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade0 : ¬build basicOps T.toFinset 6 sig0.toFinset := stockLower sig0 6 bank6 safe6 (by decide) (by decide +kernel)
def sig1 : List W := [65031, 32, 56, 65097, 146, 292, 480, 498]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade1 : ¬build basicOps T.toFinset 6 sig1.toFinset := stockLower sig1 6 bank6 safe6 (by decide) (by decide +kernel)
def sig2 : List W := [65031, 56, 65097, 146, 292, 65319, 448, 65511]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade2 : ¬build basicOps T.toFinset 7 sig2.toFinset := stockLower sig2 7 bank7 safe7 (by decide) (by decide +kernel)
def sig3 : List W := [4, 65031, 56, 65097, 146, 292, 448, 484]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade3 : ¬build basicOps T.toFinset 7 sig3.toFinset := stockLower sig3 7 bank7 safe7 (by decide) (by decide +kernel)
def sig4 : List W := [65031, 34, 56, 65097, 146, 292, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade4 : ¬build basicOps T.toFinset 5 sig4.toFinset := stockLower sig4 5 bank5 safe5 (by decide) (by decide +kernel)
def sig5 : List W := [65031, 56, 65113, 146, 292, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade5 : ¬build basicOps T.toFinset 6 sig5.toFinset := stockLower sig5 6 bank6 safe6 (by decide) (by decide +kernel)
def sig6 : List W := [65031, 32, 56, 65097, 146, 316, 450]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade6 : ¬build basicOps T.toFinset 5 sig6.toFinset := stockLower sig6 5 bank5 safe5 (by decide) (by decide +kernel)
def sig7 : List W := [2, 56, 65097, 146, 65175, 292, 480]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade7 : ¬build basicOps T.toFinset 5 sig7.toFinset := stockLower sig7 5 bank5 safe5 (by decide) (by decide +kernel)
def sig8 : List W := [4, 56, 65097, 146, 65319, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade8 : ¬build basicOps T.toFinset 7 sig8.toFinset := stockLower sig8 7 bank7 safe7 (by decide) (by decide +kernel)
def sig9 : List W := [65031, 56, 65097, 146, 292, 65479, 504]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade9 : ¬build basicOps T.toFinset 7 sig9.toFinset := stockLower sig9 7 bank7 safe7 (by decide) (by decide +kernel)
def sig10 : List W := [34, 56, 65097, 65175, 186, 292, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade10 : ¬build basicOps T.toFinset 5 sig10.toFinset := stockLower sig10 5 bank5 safe5 (by decide) (by decide +kernel)
def sig11 : List W := [65031, 56, 65097, 146, 292, 450, 506]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade11 : ¬build basicOps T.toFinset 6 sig11.toFinset := stockLower sig11 6 bank6 safe6 (by decide) (by decide +kernel)
def sig12 : List W := [65031, 56, 65097, 146, 292, 480, 65511]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade12 : ¬build basicOps T.toFinset 6 sig12.toFinset := stockLower sig12 6 bank6 safe6 (by decide) (by decide +kernel)
def sig13 : List W := [4, 34, 56, 65097, 146, 65319, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade13 : ¬build basicOps T.toFinset 5 sig13.toFinset := stockLower sig13 5 bank5 safe5 (by decide) (by decide +kernel)
def sig14 : List W := [4, 56, 65097, 146, 292, 65319, 448, 65479]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade14 : ¬build basicOps T.toFinset 6 sig14.toFinset := stockLower sig14 6 bank6 safe6 (by decide) (by decide +kernel)
def sig15 : List W := [65031, 56, 65097, 146, 178, 292, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade15 : ¬build basicOps T.toFinset 7 sig15.toFinset := stockLower sig15 7 bank7 safe7 (by decide) (by decide +kernel)
def sig16 : List W := [65031, 56, 65097, 146, 292, 65319, 65391, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade16 : ¬build basicOps T.toFinset 7 sig16.toFinset := stockLower sig16 7 bank7 safe7 (by decide) (by decide +kernel)
def sig17 : List W := [65031, 56, 65097, 146, 292, 294, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade17 : ¬build basicOps T.toFinset 7 sig17.toFinset := stockLower sig17 7 bank7 safe7 (by decide) (by decide +kernel)
def sig18 : List W := [2, 65031, 56, 65097, 146, 316, 480]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade18 : ¬build basicOps T.toFinset 5 sig18.toFinset := stockLower sig18 5 bank5 safe5 (by decide) (by decide +kernel)
def sig19 : List W := [32, 56, 65097, 146, 65175, 292, 450]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade19 : ¬build basicOps T.toFinset 5 sig19.toFinset := stockLower sig19 5 bank5 safe5 (by decide) (by decide +kernel)
def sig20 : List W := [65031, 34, 65097, 146, 186, 316, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade20 : ¬build basicOps T.toFinset 5 sig20.toFinset := stockLower sig20 5 bank5 safe5 (by decide) (by decide +kernel)
def sig21 : List W := [4, 65031, 56, 65097, 146, 292, 448, 504]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade21 : ¬build basicOps T.toFinset 7 sig21.toFinset := stockLower sig21 7 bank7 safe7 (by decide) (by decide +kernel)
def sig22 : List W := [2, 65031, 56, 65097, 146, 292, 450, 504]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade22 : ¬build basicOps T.toFinset 6 sig22.toFinset := stockLower sig22 6 bank6 safe6 (by decide) (by decide +kernel)
def sig23 : List W := [65031, 32, 56, 65097, 146, 292, 65479, 480]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade23 : ¬build basicOps T.toFinset 6 sig23.toFinset := stockLower sig23 6 bank6 safe6 (by decide) (by decide +kernel)
def sig24 : List W := [56, 65097, 65175, 292, 316, 450]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade24 : ¬build basicOps T.toFinset 5 sig24.toFinset := stockLower sig24 5 bank5 safe5 (by decide) (by decide +kernel)
def sig25 : List W := [65031, 65097, 146, 65175, 316, 480]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade25 : ¬build basicOps T.toFinset 5 sig25.toFinset := stockLower sig25 5 bank5 safe5 (by decide) (by decide +kernel)
def sig26 : List W := [65031, 56, 65097, 146, 292, 65319, 448, 65479]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade26 : ¬build basicOps T.toFinset 7 sig26.toFinset := stockLower sig26 7 bank7 safe7 (by decide) (by decide +kernel)
def sig27 : List W := [56, 65097, 146, 65175, 186, 292, 448, 65479]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade27 : ¬build basicOps T.toFinset 6 sig27.toFinset := stockLower sig27 6 bank6 safe6 (by decide) (by decide +kernel)
def sig28 : List W := [2, 56, 65097, 65175, 292, 448, 466]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade28 : ¬build basicOps T.toFinset 6 sig28.toFinset := stockLower sig28 6 bank6 safe6 (by decide) (by decide +kernel)
def sig29 : List W := [65031, 32, 65097, 146, 316, 448, 484]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade29 : ¬build basicOps T.toFinset 6 sig29.toFinset := stockLower sig29 6 bank6 safe6 (by decide) (by decide +kernel)
def rolls : Array Ticket := #[⟨sig0,6,grade0⟩, ⟨sig1,6,grade1⟩, ⟨sig2,7,grade2⟩, ⟨sig3,7,grade3⟩, ⟨sig4,5,grade4⟩, ⟨sig5,6,grade5⟩, ⟨sig6,5,grade6⟩, ⟨sig7,5,grade7⟩, ⟨sig8,7,grade8⟩, ⟨sig9,7,grade9⟩, ⟨sig10,5,grade10⟩, ⟨sig11,6,grade11⟩, ⟨sig12,6,grade12⟩, ⟨sig13,5,grade13⟩, ⟨sig14,6,grade14⟩, ⟨sig15,7,grade15⟩, ⟨sig16,7,grade16⟩, ⟨sig17,7,grade17⟩, ⟨sig18,5,grade18⟩, ⟨sig19,5,grade19⟩, ⟨sig20,5,grade20⟩, ⟨sig21,7,grade21⟩, ⟨sig22,6,grade22⟩, ⟨sig23,6,grade23⟩, ⟨sig24,5,grade24⟩, ⟨sig25,5,grade25⟩, ⟨sig26,7,grade26⟩, ⟨sig27,6,grade27⟩, ⟨sig28,6,grade28⟩, ⟨sig29,6,grade29⟩]
def spare : Ticket := ⟨Minor0.minorRaw,8,Minor0.lower⟩
def test (d : Ticket) (k code : Nat) (ws : List W) := Wide.chartCheck targets T d.signal k (d.left+1) 9 code ws
theorem test_ok (d : Ticket) (k code : Nat) (ws : List W) (h : test d k code ws=true) :
    ¬live basicOps targets.toFinset k ws.toFinset :=
  Wide.chartCheck_sound targets T d.signal k (d.left+1) 9 code ws (by simpa using d.bound) (nonconstantList _ (by decide +kernel)) h
def blended (i k : Nat) (ws : List W) : Bool :=
  if i<58 then cutMain i k ws else test (rolls[(i-58)/2]?.getD spare) k
    (if (i-58)%2=0 then 49184909649 else 63831639636) ws
theorem blended_ok (i k : Nat) (ws : List W) (h : blended i k ws=true) : ¬live basicOps targets.toFinset k ws.toFinset := by
  unfold blended at h
  split at h
  · exact cutMain_ok _ _ _ h
  · exact test_ok _ _ _ _ h
end ExtraPrice
def root0 : Cache := .leaf
theorem rootSafe0 : knownSafe targets 0 root0 := by intro w h; simp [root0,Cache.contains] at h
def root1 : Cache := .leaf
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root1_ok : root1.inspect (nodeTestFields targets 0 root0 (fun tag ws => ExtraPrice.blended tag 0 ws))=true := by decide +kernel
theorem rootSafe1 : knownSafe targets 1 root1 := certifiedNodeFields targets (nonconstantList _ (by decide +kernel)) 0 _ _ rootSafe0 _ (fun t w => ExtraPrice.blended_ok t _ w) root1_ok
def root2 : Cache := .leaf
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root2_ok : root2.inspect (nodeTestFields targets 1 root1 (fun tag ws => ExtraPrice.blended tag 1 ws))=true := by decide +kernel
theorem rootSafe2 : knownSafe targets 2 root2 := certifiedNodeFields targets (nonconstantList _ (by decide +kernel)) 1 _ _ rootSafe1 _ (fun t w => ExtraPrice.blended_ok t _ w) root2_ok
def root3 : Cache := .leaf
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root3_ok : root3.inspect (nodeTestFields targets 2 root2 (fun tag ws => ExtraPrice.blended tag 2 ws))=true := by decide +kernel
theorem rootSafe3 : knownSafe targets 3 root3 := certifiedNodeFields targets (nonconstantList _ (by decide +kernel)) 2 _ _ rootSafe2 _ (fun t w => ExtraPrice.blended_ok t _ w) root3_ok
def root4 : Cache := (.node [15, 4369, 8946, 20292, 63656, 64648] (limbs64 [9972466161924113159, 16897]) .leaf .leaf)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root4_ok : root4.inspect (nodeTestFields targets 3 root3 (fun tag ws => ExtraPrice.blended tag 3 ws))=true := by decide +kernel
theorem rootSafe4 : knownSafe targets 4 root4 := certifiedNodeFields targets (nonconstantList _ (by decide +kernel)) 3 _ _ rootSafe3 _ (fun t w => ExtraPrice.blended_ok t _ w) root4_ok
def root5 : Cache := (.node [15, 1024, 4369, 8946, 20292, 63624, 63656] (limbs64 [3065379371617813255, 19969]) (.node [15, 32, 4369, 8946, 20292, 64716, 65416] (limbs64 [1547362656578896651, 5504175135045]) (.node [15, 32, 4369, 8946, 20292, 63624, 64648] (limbs64 [4977996165402788616, 5112202]) .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 63656, 64648] (limbs64 [1552727349350564617, 1107403333]) .leaf .leaf)) (.node [15, 3840, 4369, 8946, 17476, 63656, 64648] (limbs64 [3056339461892145929, 1107397201]) (.node [15, 1024, 4369, 8946, 20292, 63736, 64170] (limbs64 [3073227442566660875, 3305674270001]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root5_ok : root5.inspect (nodeTestFields targets 4 root4 (fun tag ws => ExtraPrice.blended tag 4 ws))=true := by decide +kernel
theorem rootSafe5 : knownSafe targets 5 root5 := certifiedNodeFields targets (nonconstantList _ (by decide +kernel)) 4 _ _ rootSafe4 _ (fun t w => ExtraPrice.blended_ok t _ w) root5_ok
def root6LLLL : Cache := (.node [15, 32, 240, 4369, 8738, 20292, 64716, 65416] (limbs64 [1534647834185888267, 11692349606054225733]) (.node [15, 32, 240, 4369, 8738, 20292, 63624, 64648] (limbs64 [1541722676637008649, 1644268101]) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 64680] (limbs64 [9965361149080104970, 51986322232579]) .leaf .leaf) .leaf) (.node [15, 32, 1024, 4369, 8946, 20292, 63624] (limbs64 [903610976041168916, 6075721442041096739, 4741735878599281750, 373307585]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6LLLL_ok : root6LLLL.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := by decide +kernel
def root6LLLR : Cache := (.node [15, 32, 3840, 4369, 8946, 20292, 63624, 64716] (limbs64 [7662490087615890187, 254284069361763605]) (.node [15, 32, 3840, 4369, 8946, 17476, 64716, 65416] (limbs64 [9973917517188174604, 1408858094643733]) .leaf .leaf) (.node [15, 32, 4369, 8946, 17476, 20292, 63624, 65416] (limbs64 [7662497136458796043, 272440304047827477]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6LLLR_ok : root6LLLR.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := by decide +kernel
def root6LLL : Cache := .node [15, 32, 3840, 4369, 8946, 17476, 63624, 64648] (limbs64 [10765164567527359243, 85768521722389]) root6LLLL root6LLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6LLL_ok : root6LLL.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root6LLLL_ok root6LLLR_ok
def root6LLRL : Cache := (.node [15, 240, 1024, 4369, 8946, 20292, 63624, 64170] (limbs64 [11990078725720638219, 266853686813803818]) (.node [15, 240, 1024, 4369, 8738, 20292, 63736, 64170] (limbs64 [1541722094265180941, 216640789839950122]) (.node [15, 240, 1024, 4369, 8738, 20292, 63624, 63656] (limbs64 [9973868549662638859, 107757594874636]) .leaf .leaf) .leaf) (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 64680] (limbs64 [9985908937618777355, 13878046941713667]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6LLRL_ok : root6LLRL.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := by decide +kernel
def root6LLRR : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 62496] (limbs64 [3031919141823288587, 1202400642841510772]) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 64680] (limbs64 [4983819691316933130, 6943201238323971]) .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 64680] (limbs64 [9965343808496571657, 19386559841557]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6LLRR_ok : root6LLRR.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := by decide +kernel
def root6LLR : Cache := .node [15, 240, 3840, 4369, 8738, 12066, 17476, 64680] (limbs64 [9949905588198961418, 7013024524477187]) root6LLRL root6LLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6LLR_ok : root6LLR.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root6LLRL_ok root6LLRR_ok
def root6LL : Cache := .node [15, 240, 1024, 3840, 4369, 8738, 17476, 64680] (limbs64 [10107523514394931210, 38895266441731]) root6LLL root6LLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6LL_ok : root6LL.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root6LLL_ok root6LLR_ok
def root6LRLL : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 62464] (limbs64 [5011497124379662859, 1198907494314410978]) (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 61472] (limbs64 [15102093654401312011, 1202258803605867084]) (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 64680] (limbs64 [5011384445904972297, 18570499295786]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 62496] (limbs64 [9985908937618777355, 1202828350865081297]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6LRLL_ok : root6LRLL.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := by decide +kernel
def root6LRLR : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 64680] (limbs64 [9987371142780425482, 54765164303107]) (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 64648] (limbs64 [1523230439012706827, 1202258806484339269]) .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 61472, 64680] (limbs64 [9985971363510576393, 18295621358890]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6LRLR_ok : root6LRLR.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := by decide +kernel
def root6LRL : Cache := .node [15, 240, 3840, 4369, 8738, 17476, 36008, 63656] (limbs64 [3031878038994621707, 1198907495040042378]) root6LRLL root6LRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6LRL_ok : root6LRL.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root6LRLL_ok root6LRLR_ok
def root6LRRL : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 62496, 64680] (limbs64 [2561538929084155146, 54211119819267]) (.node [15, 240, 3840, 4369, 8738, 17476, 62496, 64648] (limbs64 [10117975529829838859, 1202400642575182339]) (.node [15, 240, 3840, 4369, 8738, 17476, 62496, 63656] (limbs64 [5518392867030380555, 1199049331396903818]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64680] (limbs64 [10117975431271613196, 3552779949048468890]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6LRRL_ok : root6LRRL.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := by decide +kernel
def root6LRRR : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 64648, 64680] (limbs64 [10776071654573550091, 13308499652322069]) (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 64680] (limbs64 [3065996305701737738, 38895266458181]) .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 64680] (limbs64 [10098084412418027537, 916928421070973443, 3790080497624435731, 558009630]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6LRRR_ok : root6LRRR.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := by decide +kernel
def root6LRR : Cache := .node [15, 240, 3840, 4369, 8738, 17476, 63656, 64648] (limbs64 [3047965641464414987, 9305177815585642]) root6LRRL root6LRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6LRR_ok : root6LRR.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root6LRRL_ok root6LRRR_ok
def root6LR : Cache := .node [15, 240, 3840, 4369, 8738, 17476, 62464, 64680] (limbs64 [1523074750740797961, 18293490682410]) root6LRL root6LRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6LR_ok : root6LR.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root6LRL_ok root6LRR_ok
def root6L : Cache := .node [15, 240, 3840, 4369, 8738, 17476, 35976, 62496] (limbs64 [13302098679070091787, 1199049331127296789]) root6LL root6LR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6L_ok : root6L.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root6LL_ok root6LR_ok
def root6RLLL : Cache := (.node [15, 240, 3840, 4881, 12066, 17476, 63624, 63736] (limbs64 [1416466007057957643, 7194087007855076629, 1]) (.node [15, 240, 3840, 4433, 8738, 17476, 63961, 64170] (limbs64 [887661176558122508, 14452055231444036172, 3]) (.node [15, 240, 3840, 4369, 8946, 17476, 34952, 62496] (limbs64 [3540677632239901197, 5116804358627563365, 36]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 8738, 17476, 20817, 63624, 64764] (limbs64 [6218929322763154955, 706057610]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6RLLL_ok : root6RLLL.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := by decide +kernel
def root6RLLR : Cache := (.node [15, 240, 3840, 8738, 17652, 20817, 63624, 63736] (limbs64 [6072298754987462155, 2353932821]) (.node [15, 240, 3840, 8738, 17476, 20817, 63736, 65416] (limbs64 [9953956028742563340, 542686616857744726]) .leaf .leaf) (.node [15, 240, 4369, 8738, 8946, 20292, 63624, 64648] (limbs64 [4977996729118556938, 154024437915145297]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6RLLR_ok : root6RLLR.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := by decide +kernel
def root6RLL : Cache := .node [15, 240, 3840, 8738, 17476, 20817, 63736, 64170] (limbs64 [9953820790875944460, 82475094360331669]) root6RLLL root6RLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6RLL_ok : root6RLL.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root6RLLL_ok root6RLLR_ok
def root6RLRL : Cache := (.node [15, 240, 4369, 8738, 20292, 64648, 65484] (limbs64 [4981909265935954452, 7445665327130807385, 5947294307690842742, 60484514081]) (.node [15, 240, 4369, 8738, 20292, 64648, 64716, 65416] (limbs64 [11351924590207636233, 83971093]) (.node [15, 240, 4369, 8738, 17476, 20292, 34952, 62496] (limbs64 [259575498090583310, 198337004487125523, 9033]) .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 20292, 64716, 64764, 65416] (limbs64 [6058832586956016651, 1729542114128524]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6RLRL_ok : root6RLRL.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := by decide +kernel
def root6RLRR : Cache := (.node [15, 1024, 3840, 4369, 8946, 17476, 63624, 63656] (limbs64 [3056409380352623368, 5112202]) (.node [15, 240, 4369, 8946, 12066, 20292, 63624, 64716] (limbs64 [4994944037801493259, 8795004827498133]) .leaf .leaf) (.node [15, 1024, 3840, 4369, 8946, 17476, 63736, 64170] (limbs64 [3065864019500134667, 7044929459640231237]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6RLRR_ok : root6RLRR.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := by decide +kernel
def root6RLR : Cache := .node [15, 240, 4369, 8738, 20292, 64716, 65416, 65450] (limbs64 [6419075408604168971, 1729543209108876]) root6RLRL root6RLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6RLR_ok : root6RLR.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root6RLRL_ok root6RLRR_ok
def root6RL : Cache := .node [15, 240, 4369, 8738, 8946, 20292, 64716, 65416] (limbs64 [4978039075211179529, 1508590704231]) root6RLL root6RLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6RL_ok : root6RL.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root6RLL_ok root6RLR_ok
def root6RRLL : Cache := (.node [15, 3840, 4369, 8946, 17476, 20292, 63736, 64170] (limbs64 [7938240946338657801, 960965614474]) (.node [15, 3840, 4369, 8946, 17476, 20292, 63624, 63656] (limbs64 [9955886845132210954, 280124119379911257]) (.node [15, 3840, 4369, 8738, 8946, 17476, 36008, 61440] (limbs64 [14162811627888193805, 14268196960804902253, 36]) .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8946, 17476, 63656, 63736, 64170] (limbs64 [7945778601203737353, 50433066]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6RRLL_ok : root6RRLL.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := by decide +kernel
def root6RRLR : Cache := (.node [15, 3840, 4369, 8946, 17476, 63736, 64170, 65450] (limbs64 [9975008378148293643, 1729543208799274]) (.node [15, 3840, 4369, 8946, 17476, 63736, 64170, 64764] (limbs64 [11180788109460374283, 1729543107405140]) .leaf .leaf) (.node [15, 3840, 4433, 8738, 17476, 17652, 63624, 64170] (limbs64 [3072039136782994955, 16413379856752723249, 1]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6RRLR_ok : root6RRLR.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := by decide +kernel
def root6RRL : Cache := .node [15, 3840, 4369, 8946, 17476, 63656, 64250] (limbs64 [4977335800617693460, 6220620089218869546, 15170666340149849689, 60350296352]) root6RRLL root6RRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6RRL_ok : root6RRL.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root6RRLL_ok root6RRLR_ok
def root6RRRL : Cache := (.node [240, 527, 3840, 4369, 8738, 17476, 63736, 64143] (limbs64 [1392822346353670411, 255879461206623011]) (.node [79, 3840, 4369, 8738, 17476, 17652, 63624, 64170] (limbs64 [3072039136787303435, 7171989023341954353, 1]) (.node [15, 4369, 8946, 12066, 17652, 20292, 63624] (limbs64 [12147732479264157969, 3070161517827722309, 2905353678704380464, 8725885590548]) .leaf .leaf) .leaf) (.node [240, 527, 3840, 4369, 12066, 17476, 63624, 63736] (limbs64 [1416466007056390923, 14092059022172906773, 1]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6RRRL_ok : root6RRRL.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := by decide +kernel
def root6RRRR : Cache := (.node [240, 2575, 3840, 4369, 8738, 17476, 64170, 64716] (limbs64 [10099968862252169484, 506094801587084121]) (.node [240, 2575, 3840, 4369, 8738, 17476, 63736, 64170] (limbs64 [10099968768131987724, 10417488445905765]) .leaf .leaf) (.node [240, 2575, 4369, 8738, 12066, 17476, 63624, 64170] (limbs64 [5840197075193236235, 2319784805]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6RRRR_ok : root6RRRR.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := by decide +kernel
def root6RRR : Cache := .node [240, 2575, 3840, 4369, 8738, 17476, 63624, 65450] (limbs64 [3034102427229616395, 2319803737]) root6RRRL root6RRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6RRR_ok : root6RRR.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root6RRRL_ok root6RRRR_ok
def root6RR : Cache := .node [15, 4369, 8738, 8946, 17652, 20292, 63624, 65416] (limbs64 [1536974762998696972, 2287268657167215244]) root6RRL root6RRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6RR_ok : root6RR.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root6RRL_ok root6RRR_ok
def root6R : Cache := .node [15, 1024, 4369, 8738, 8946, 20292, 63624, 63736] (limbs64 [11990082270672391179, 272442504417782293]) root6RL root6RR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6R_ok : root6R.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root6RL_ok root6RR_ok
def root6 : Cache := .node [15, 240, 3840, 4369, 8738, 20292, 36008, 61440] (limbs64 [7694483539837019406, 191572902820189649, 9160]) root6L root6R
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root6_ok : root6.inspect (nodeTestFields targets 5 root5 (fun tag ws => ExtraPrice.blended tag 5 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root6L_ok root6R_ok
theorem rootSafe6 : knownSafe targets 6 root6 := certifiedNodeFields targets (nonconstantList _ (by decide +kernel)) 5 _ _ rootSafe5 _ (fun t w => ExtraPrice.blended_ok t _ w) root6_ok
def root7LLLLL : Cache := (.node [15, 32, 240, 3840, 4369, 8738, 17476, 34984, 62464] (limbs64 [1390533158840407308, 3443286560945199476]) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 34952, 62496] (limbs64 [2527417186844513550, 196076408075339020, 12233]) (.node [15, 32, 240, 1024, 4369, 8738, 20292, 63624] (limbs64 [221604962971807764, 3564112114197597219, 9731731966635975308, 13889527363449409656, 30811]) .leaf .leaf) .leaf) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 35976, 64648] (limbs64 [7317244690442101516, 8018663028933924245, 15]) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 35976, 61472] (limbs64 [8524209680634504460, 3406976217865602316]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LLLLL_ok : root7LLLLL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7LLLLR : Cache := (.node [15, 32, 240, 3840, 4369, 8738, 17476, 64648] (limbs64 [11118415945543643153, 13372746909740245781, 2900494358930133772, 9078261355745568]) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624, 64648] (limbs64 [7299379022735934221, 152029663400853]) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 62464, 64648] (limbs64 [1556640785446021643, 1094314251516191637]) .leaf .leaf) .leaf) (.node [15, 32, 240, 3840, 4369, 8738, 20292, 63624, 64716] (limbs64 [1560047897768297226, 16211139005555313221, 112]) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 64716, 65416] (limbs64 [1552629494685823498, 5846168784572400938]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LLLLR_ok : root7LLLLR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7LLLL : Cache := .node [15, 32, 240, 3840, 4369, 8738, 17476, 36008, 61440] (limbs64 [13856471639441171725, 5188958666737648601, 47]) root7LLLLL root7LLLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LLLL_ok : root7LLLL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7LLLLL_ok root7LLLLR_ok
def root7LLLRL : Cache := (.node [15, 32, 240, 4369, 8738, 17476, 20292, 63624, 65416] (limbs64 [7685547022476577803, 4165837378829292954, 30961]) (.node [15, 32, 240, 3840, 4369, 8946, 17476, 63624, 65416] (limbs64 [3069032803943777036, 8325192776334805573, 7402690]) (.node [15, 32, 240, 3840, 4369, 8946, 17476, 63624, 64716] (limbs64 [4982061572065526541, 7350871193229304469, 2375]) .leaf .leaf) .leaf) (.node [15, 32, 1024, 4369, 8946, 20292, 34952, 61440] (limbs64 [4986051934346875672, 2525545725231240588, 12007254476664411980, 2049200233137443240, 2034550136191061767, 15]) (.node [15, 32, 1024, 3840, 4369, 8946, 17476, 63624] (limbs64 [255618058472321044, 5515350618935725075, 9731731759146882129, 11629423565413044339, 30800]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LLLRL_ok : root7LLLRL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7LLLRR : Cache := (.node [15, 32, 3840, 4369, 8946, 17476, 20292, 63624] (limbs64 [9949975552676065300, 5858242630483408426, 9767764062153300308, 16231693270044389475, 133650721009]) (.node [15, 32, 3840, 4369, 8738, 8946, 17476, 63624, 65416] (limbs64 [7283861469107391502, 263633804319861386, 608231]) (.node [15, 32, 3840, 4369, 8738, 8946, 17476, 63624, 64716] (limbs64 [2528043642842319885, 506244210042774165, 2029306355]) .leaf .leaf) .leaf) (.node [15, 32, 3840, 4369, 8946, 17476, 63624, 64250] (limbs64 [7299363178365055256, 11712194726014036629, 8752310943135192145, 4355232218777258651, 495370]) (.node [15, 32, 3840, 4369, 8946, 17476, 63624, 63656] (limbs64 [5515398964927883791, 1416546207107147020, 5334839222115336216, 9440736759175697155, 81626661937345]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LLLRR_ok : root7LLLRR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7LLLR : Cache := .node [15, 32, 3840, 4369, 8738, 8946, 17476, 35976, 61440] (limbs64 [14162747757431056911, 15099000730376824085, 309289219]) root7LLLRL root7LLLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LLLR_ok : root7LLLR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7LLLRL_ok root7LLLRR_ok
def root7LLL : Cache := .node [15, 32, 240, 3840, 4369, 8946, 17476, 34952, 62464] (limbs64 [3040249721593895438, 258803968577791301, 1191904]) root7LLLL root7LLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LLL_ok : root7LLL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7LLLL_ok root7LLLR_ok
def root7LLRLL : Cache := (.node [15, 240, 512, 3840, 4369, 12066, 17476, 63624, 63736] (limbs64 [1416466007057957645, 9873468846129833237, 14805830]) (.node [15, 64, 3840, 4369, 8738, 17476, 17652, 63624, 64170] (limbs64 [3072039136787303437, 505974834611373361, 15852549]) (.node [15, 32, 3840, 4369, 8946, 17476, 63624, 65416] (limbs64 [9972649779295359765, 5477406892221950485, 1013194988627317841, 14385931639682352071, 2088296547]) .leaf .leaf) .leaf) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 34984, 62464] (limbs64 [13370100174795676172, 2549040560726510092]) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 34952, 62496] (limbs64 [10101612746036832781, 16213673841005298617, 35]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LLRLL_ok : root7LLRLL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7LLRLR : Cache := (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 61472, 63656] (limbs64 [3069920461481317643, 1054934143055762282]) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 36008, 61440] (limbs64 [13874503333061171725, 6918322417792844774, 35]) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 35976, 61472] (limbs64 [10101612746036832781, 16213752199009403878, 35]) .leaf .leaf) .leaf) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63656] (limbs64 [1411145435394207761, 916933832526367274, 2161833374255057955, 4548481549272076]) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624, 63656] (limbs64 [5011497186497987340, 593983312652]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LLRLR_ok : root7LLRLR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7LLRL : Cache := .node [15, 240, 1024, 3840, 4369, 8738, 17476, 34984, 63656] (limbs64 [9985926687143301899, 1269416974755698074]) root7LLRLL root7LLRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LLRL_ok : root7LLRL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7LLRLL_ok root7LLRLR_ok
def root7LLRRL : Cache := (.node [15, 240, 1024, 3840, 4369, 8738, 20292, 63624, 64170] (limbs64 [5842269762908521229, 7495020689220078186, 2375]) (.node [15, 240, 1024, 3840, 4369, 8738, 20292, 63624, 63736] (limbs64 [7729695537172251405, 9873707137888524938, 1895096948]) (.node [15, 240, 1024, 3840, 4369, 8738, 20292, 34984, 61440] (limbs64 [14432963695964546319, 13288791085499976298, 300933123]) .leaf .leaf) .leaf) (.node [15, 240, 1024, 4369, 8738, 8946, 20292, 63624] (limbs64 [4977996067659575316, 6210928242187269674, 9767764062189554777, 16246178246496415907, 73521178865]) (.node [15, 240, 1024, 3840, 4369, 8946, 17476, 63624, 64170] (limbs64 [3051641248706659082, 9009318052412155205, 112]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LLRRL_ok : root7LLRRL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7LLRRR : Cache := (.node [15, 240, 1024, 4369, 8738, 20292, 63624, 63736] (limbs64 [7297507133875757845, 7711159081646791210, 1013214982996921462, 14385931657130656711, 942215651]) (.node [15, 240, 1024, 4369, 8738, 17476, 20292, 63624, 64170] (limbs64 [1557799673032084492, 17584030461228827946, 7927009]) (.node [15, 240, 1024, 4369, 8738, 17476, 20292, 63624, 63736] (limbs64 [4983996689033333774, 263067547594397014, 608233]) .leaf .leaf) .leaf) (.node [15, 240, 1024, 4369, 8738, 20292, 63624, 64648] (limbs64 [10107505843670508815, 2565515125969931276, 5626447366711312664, 9585977916414562959, 11081692259283]) (.node [15, 240, 1024, 4369, 8738, 20292, 63624, 64170] (limbs64 [9950124232179196692, 11208422714717660492, 9731733134883989154, 16413268892144783907, 3942641]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LLRRR_ok : root7LLRRR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7LLRR : Cache := .node [15, 240, 1024, 4369, 8738, 17476, 20292, 34952, 61472] (limbs64 [259575498090583310, 279914569630296595, 1159009]) root7LLRRL root7LLRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LLRR_ok : root7LLRR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7LLRRL_ok root7LLRRR_ok
def root7LLR : Cache := .node [15, 240, 1024, 3840, 4369, 8738, 17476, 63736, 64170] (limbs64 [1534615370160533770, 3522452114340416042]) root7LLRL root7LLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LLR_ok : root7LLR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7LLRL_ok root7LLRR_ok
def root7LL : Cache := .node [15, 32, 3840, 4369, 8946, 17476, 63624, 64716] (limbs64 [7650193601309971220, 5858235929479976195, 5120046827581298260, 16413262312072441033, 3938545]) root7LLL root7LLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LL_ok : root7LL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7LLL_ok root7LLR_ok
def root7LRLLL : Cache := (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 34952, 62496] (limbs64 [3478225431907625486, 196034307587466515, 12622]) (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 17652, 63624] (limbs64 [1370108678708261389, 14844863202602599722, 6274]) (.node [15, 240, 1056, 3840, 4369, 8738, 12066, 17476, 63624] (limbs64 [1514170882911301901, 14916939343117781539, 6338]) .leaf .leaf) .leaf) (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 63624] (limbs64 [5011549960522821649, 9977273256825261162, 8129525370028603797, 2916258746572146190, 2164426180]) (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 36008, 61440] (limbs64 [13874488098200118542, 203095371267085603, 12622]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LRLLL_ok : root7LRLLL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7LRLLR : Cache := (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 62464, 64648] (limbs64 [4977923461271400716, 7622632135540970838, 3576219579]) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 35976, 64648] (limbs64 [1532785233674617868, 2182002616193148249, 1147478811]) (.node [15, 240, 2560, 3840, 4369, 8738, 17476, 63736, 64170] (limbs64 [9965361019423684878, 263913081109063210, 53897]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 64648] (limbs64 [4981849303894650897, 916928420786886998, 4629738077375976529, 1684505283378123554, 2463530945186236170]) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 64648] (limbs64 [6216398103074439948, 353823484090322009, 95504875770]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LRLLR_ok : root7LRLLR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7LRLL : Cache := .node [15, 240, 2560, 3840, 4369, 8738, 17476, 63624, 65450] (limbs64 [10021429917986388238, 43780737524715945]) root7LRLLL root7LRLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LRLL_ok : root7LRLL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7LRLLL_ok root7LRLLR_ok
def root7LRLRL : Cache := (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 36008, 61440] (limbs64 [921102854117470477, 5693643743711349781, 6378]) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 34952, 62496] (limbs64 [230076406357977613, 5693597327446123285, 6378]) (.node [15, 240, 3840, 4369, 8738, 8946, 20292, 63624, 64716] (limbs64 [1560048630028239627, 15206191955573097763, 1]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 64136] (limbs64 [12111600423448869134, 404650400988957516, 3246638853]) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 63688] (limbs64 [12216690515364214285, 9584861827437386005, 91122]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LRLRL_ok : root7LRLRL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7LRLRR : Cache := (.node [15, 240, 3840, 4369, 8738, 16448, 17476, 63624, 64764] (limbs64 [6218499315007223310, 42091977741309350]) (.node [15, 240, 3840, 4369, 8738, 12066, 20292, 63624, 64716] (limbs64 [6419207711845722891, 4871633689870217797, 3695585]) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 64716, 65416] (limbs64 [9949897732785895435, 9411262104204346266, 81]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 34952, 62496] (limbs64 [230416451735229709, 14844911606798035475, 6314]) (.node [15, 240, 3840, 4369, 8738, 16448, 17476, 63736, 64170] (limbs64 [3036291479884920334, 263863326657120837, 50085]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LRLRR_ok : root7LRLRR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7LRLR : Cache := .node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 65484] (limbs64 [4977924040016328717, 9584971292355500633, 123847]) root7LRLRL root7LRLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LRLR_ok : root7LRLR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7LRLRL_ok root7LRLRR_ok
def root7LRL : Cache := .node [15, 240, 3840, 4369, 8738, 8946, 17476, 64716, 65416] (limbs64 [2528080711072216589, 4540646067084547653, 351]) root7LRLL root7LRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LRL_ok : root7LRL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7LRLL_ok root7LRLR_ok
def root7LRRLL : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 65484] (limbs64 [4978039075463492109, 361592654727637590, 115591]) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 64136] (limbs64 [3056409589581216015, 11712295169802593605, 5971772676]) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 63688] (limbs64 [6064673684614018574, 406008306521705543, 3246638853]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 34984, 63656] (limbs64 [3056338912706545676, 10730397732126956170, 2086995793]) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 64716, 65416] (limbs64 [4983949962053874187, 9463053501649388394, 81]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LRRLL_ok : root7LRRLL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7LRRLR : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63736, 64170] (limbs64 [1380999811879794189, 13691973825173800330, 223]) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63656] (limbs64 [9955791143446114321, 916949414052525674, 2206766291314321830, 1890491911245071884, 4481601081377522293]) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 63656] (limbs64 [9973830587134575372, 9576632652996611226, 95512215801]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 62464, 62496] (limbs64 [10107539995945675278, 268134097272280396, 1093577]) (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 61472, 62496] (limbs64 [3031878620035159309, 16214006056186246704, 4259]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LRRLR_ok : root7LRRLR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7LRRL : Cache := .node [15, 240, 3840, 4369, 8738, 17476, 20292, 61472, 63656] (limbs64 [7649947821924495884, 7199856918960380554, 2489562932]) root7LRRLL root7LRRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LRRL_ok : root7LRRL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7LRRLL_ok root7LRRLR_ok
def root7LRRRL : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 63656, 63736] (limbs64 [3047832088919512331, 1748234800564837]) (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 62464] (limbs64 [10742040603059563028, 10118051753528477145, 6826625954843113882, 5664761692889586706, 7]) (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 36008, 61440] (limbs64 [13874581282338587918, 280016517838640460, 1155552]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 36008, 61440] (limbs64 [10107601579715824141, 5189221634246174400, 4335]) (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 63656, 64170] (limbs64 [1414814476167582986, 6829038179722]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LRRRL_ok : root7LRRRL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7LRRRR : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 61440] (limbs64 [14153146104636256277, 1572189985624656938, 14054857886325258650, 11619996267444769313, 2128]) (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 64648, 65416] (limbs64 [1552654536100440587, 1749334182483525]) (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 64648, 64716] (limbs64 [2544969492741253642, 6833329314442]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 61472, 63656, 63736] (limbs64 [1560661278824031498, 6760321141829]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LRRRR_ok : root7LRRRR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7LRRR : Cache := .node [15, 240, 3840, 4369, 8738, 17476, 35976, 61472] (limbs64 [7648125933172299028, 9972461020291155340, 2142319323704310165, 10312745880167258386, 7]) root7LRRRL root7LRRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LRRR_ok : root7LRRR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7LRRRL_ok root7LRRRR_ok
def root7LRR : Cache := .node [15, 240, 3840, 4369, 8738, 17476, 34952, 62496] (limbs64 [7648126127801876501, 9972398339538717765, 14054811174513203605, 11620288823037604065, 2160]) root7LRRL root7LRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LRR_ok : root7LRR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7LRRL_ok root7LRRR_ok
def root7LR : Cache := .node [15, 240, 3840, 4369, 8738, 17476, 17652, 36008, 61440] (limbs64 [920024143910023693, 14844958185806906666, 6314]) root7LRL root7LRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7LR_ok : root7LR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7LRL_ok root7LRR_ok
def root7L : Cache := .node [15, 240, 1024, 4369, 8738, 20292, 63624, 65484] (limbs64 [5865740783264723480, 6062713069539990154, 13306352007689112694, 4406862135516072633, 495366]) root7LL root7LR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7L_ok : root7L.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7LL_ok root7LR_ok
def root7RLLLL : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64250, 64764] (limbs64 [7945778158669401100, 544656872026838358]) (.node [15, 240, 3840, 4369, 8738, 17476, 62464, 64648, 65416] (limbs64 [3050179546545625610, 6764616238474]) (.node [15, 240, 3840, 4369, 8738, 17476, 62464, 64648, 64716] (limbs64 [5846670999354710539, 1731741723470442]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64764, 65484] (limbs64 [1523215357229335308, 508628077372926548]) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64250, 65450] (limbs64 [1518641663736742669, 1081590984823301465, 7]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RLLLL_ok : root7RLLLL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7RLLLR : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 64170] (limbs64 [4983982348171604243, 7281278411077821034, 7080935231945481100, 8136106232822634558, 1950033517664]) (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 63736, 64170] (limbs64 [7297260254862385931, 3304107677077]) (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 63736] (limbs64 [4977474459455058963, 2523029867827931148, 2523292408658818670, 8134140881554870417, 10176975748152]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 64136] (limbs64 [4977476125252514839, 5482562576420525068, 12152571577465447330, 2169741272909383948, 25413604]) (.node [15, 240, 3840, 4369, 8738, 17476, 63688, 64170] (limbs64 [1534753456167252247, 4977593134718462467, 13378402957040441768, 1016749723853359372, 31655823]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RLLLR_ok : root7RLLLR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7RLLL : Cache := .node [15, 240, 3840, 4369, 8738, 17476, 63624, 65450, 65484] (limbs64 [11351924375307422732, 544656576026864209]) root7RLLLL root7RLLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RLLL_ok : root7RLLL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7RLLLL_ok root7RLLLR_ok
def root7RLLRL : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 64648, 64716] (limbs64 [11106724765697241618, 1372636407747331370, 5810281824789096268, 6949301901016569770, 7617318428]) (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 64170, 65450] (limbs64 [1552737988421815307, 1729542077720725]) (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 64170, 64764] (limbs64 [4981997096016347915, 1729542889316965]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 64648, 65416] (limbs64 [9953875850335811603, 1370092970407449612, 2523292409045805649, 8133856018052434065, 1385383466040]) (.node [15, 240, 3840, 4369, 8738, 17476, 64648, 64716, 65416] (limbs64 [7676987294273311499, 5504204674458]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RLLRL_ok : root7RLLRL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7RLLRR : Cache := (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 63624, 64170] (limbs64 [5018745452209963788, 14407022473063999854, 33093571]) (.node [15, 240, 3840, 4369, 8738, 17476, 64716, 65416, 65484] (limbs64 [9973823112822199052, 190561360712177050]) (.node [15, 240, 3840, 4369, 8738, 17476, 64716, 65416, 65450] (limbs64 [5842127462052004619, 1729541878160010]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 63624, 65416] (limbs64 [7661933665675011854, 416735171741813914, 3353593743]) (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 63624, 64716] (limbs64 [6216398131106673165, 1083575969990469482, 3967280499450823]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RLLRR_ok : root7RLLRR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7RLLR : Cache := .node [15, 240, 3840, 4369, 8738, 17476, 64716, 64764, 65416] (limbs64 [3047984730027002891, 1729541824670292]) root7RLLRL root7RLLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RLLR_ok : root7RLLR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7RLLRL_ok root7RLLRR_ok
def root7RLL : Cache := .node [15, 240, 3840, 4369, 8738, 17476, 63736, 64170, 64250] (limbs64 [7297260259157353228, 118503758201755029]) root7RLLL root7RLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RLL_ok : root7RLL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7RLLL_ok root7RLLR_ok
def root7RLRLL : Cache := (.node [15, 240, 3840, 4369, 8738, 20292, 63624, 64716, 64764] (limbs64 [1560047897768297226, 126953070067882580]) (.node [15, 240, 3840, 4369, 8738, 20292, 63624, 64648] (limbs64 [2541461037038371601, 9967680990084418646, 6958380583460186522, 3486002308486468516, 1737369460547126760, 413685908999]) (.node [15, 240, 3840, 4369, 8738, 20292, 63624, 63736, 64764] (limbs64 [4978067633104683787, 254256581842725718]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 63624, 63736] (limbs64 [10765102993651374862, 415642459048643722, 3351496591]) (.node [15, 240, 3840, 4369, 8738, 20292, 64716, 65416] (limbs64 [1532677513458899218, 7444745515862021123, 17862198672849734262, 17339390533674341496, 42273337]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RLRLL_ok : root7RLRLL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7RLRLR : Cache := (.node [15, 240, 3840, 4369, 8946, 17476, 20292, 63624, 64170] (limbs64 [1412821835536859915, 14954044257324075562, 1217]) (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 63624, 65416] (limbs64 [12166925554374869773, 10306076965177993809, 1623319526]) (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 63624, 64716] (limbs64 [5846787883953619726, 404593161758479754, 16674709391]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8946, 17476, 63624, 64170, 65450] (limbs64 [3051641248506118922, 126953070063364197]) (.node [15, 240, 3840, 4369, 8946, 17476, 63624, 63656] (limbs64 [1407984726548349712, 6216388778938109029, 2033534808147697314, 2031157660736693510, 511189680943989134, 13702889670]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RLRLR_ok : root7RLRLR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7RLRL : Cache := .node [15, 240, 3840, 4369, 8946, 12066, 17476, 63624, 64250] (limbs64 [7301485055269077773, 9441137411182201493, 14779265]) root7RLRLL root7RLRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RLRL_ok : root7RLRL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7RLRLL_ok root7RLRLR_ok
def root7RLRRL : Cache := (.node [15, 240, 3840, 4433, 8738, 17476, 63624, 63736] (limbs64 [11106742051075913233, 6074414805624392234, 1765591178701744546, 4357428324289719820, 34959625990]) (.node [15, 240, 3840, 4433, 8738, 17476, 63624, 63688] (limbs64 [11178782090251904531, 1416395953578001706, 6937655668142922060, 2441311110072379444, 32464321560]) (.node [15, 240, 3840, 4369, 8946, 17476, 63736, 64170] (limbs64 [3065301073589806610, 6216388778698958083, 17429853108623221403, 8116018551036762136, 25364220]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4433, 8738, 17476, 63624, 64170] (limbs64 [9949898505257264659, 3536354865893681819, 6976791680727013708, 5902353261826676793, 253690960]) (.node [15, 240, 3840, 4433, 8738, 17476, 63624, 63961] (limbs64 [5856688405142238741, 5490072753973045914, 10308661110790379860, 15178571362608367826, 1014518241]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RLRRL_ok : root7RLRRL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7RLRRR : Cache := (.node [15, 240, 3840, 4881, 8738, 17476, 63624, 64409] (limbs64 [7297822762429184277, 3459701480455280034, 10308924980325537361, 4868121233291781074, 26828927465]) (.node [15, 240, 3840, 4881, 8738, 17476, 63624, 64170] (limbs64 [7971972786549291282, 5850478578715921546, 3485792193588274828, 8716648092317518872, 16236942396]) (.node [15, 240, 3840, 4881, 8738, 17476, 63624, 64136] (limbs64 [7427283692239280403, 2545673581617890581, 6919640170070038097, 4747852300250781936, 10989747320]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 8738, 17476, 20817, 63624, 63736] (limbs64 [12149044446550226449, 6062841438869001475, 2918512683308198306, 34042959960219277]) (.node [15, 240, 3840, 8738, 16448, 17476, 20817, 63624, 63736] (limbs64 [6218984085735273996, 180977243530]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RLRRR_ok : root7RLRRR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7RLRR : Cache := .node [15, 240, 3840, 4881, 8738, 17476, 63624, 63736] (limbs64 [4978039952033514259, 2567766832212349799, 11804657082579578454, 5900498089376487552, 215000431642]) root7RLRRL root7RLRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RLRR_ok : root7RLRR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7RLRRL_ok root7RLRRR_ok
def root7RLR : Cache := .node [15, 240, 3840, 4369, 8946, 17476, 63624, 65416, 65450] (limbs64 [7289736885379990283, 254256582073096074]) root7RLRL root7RLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RLR_ok : root7RLR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7RLRL_ok root7RLRR_ok
def root7RL : Cache := .node [15, 240, 3840, 4369, 8738, 17652, 20292, 63624, 65484] (limbs64 [6100172931526230797, 361898249077234282, 14778695]) root7RLL root7RLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RL_ok : root7RL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7RLL_ok root7RLR_ok
def root7RRLLL : Cache := (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 63624, 65416] (limbs64 [6432571326494210061, 10306954617084848794, 4256056518763463]) (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 63624, 64716] (limbs64 [9949988990678113549, 10305822109615757905, 13091783]) (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 63624, 63736] (limbs64 [1560661574694538252, 14407303946440186507, 33284579]) .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 12066, 17652, 20292, 63624] (limbs64 [12004984057156071699, 7939893046738029686, 14089245436865059722, 2351942847580346609, 17350562646814]) (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 63624, 65484] (limbs64 [9990696982614379533, 9585184227354892698, 15827271]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RRLLL_ok : root7RRLLL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7RRLLR : Cache := (.node [15, 240, 4369, 8738, 17476, 20292, 63624, 64648] (limbs64 [10238243630056606736, 6074276192516919571, 10675942905363373734, 15001552416267299096, 10312733176514151943, 1615954690]) (.node [15, 240, 4369, 8738, 17476, 20292, 63624, 64170, 65450] (limbs64 [1388702481261530123, 272410618238757457]) (.node [15, 240, 4369, 8738, 17476, 17652, 20292, 63624, 65416] (limbs64 [6216496481563348491, 11804925316477102613, 3957745]) .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 17476, 20292, 64716, 65416] (limbs64 [5041803201334105618, 6064663749817749772, 5891701232044186998, 2907005971974731064, 42273341]) (.node [15, 240, 4369, 8738, 17476, 20292, 63624, 65416, 65450] (limbs64 [5019715966998416394, 135960819072133713]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RRLLR_ok : root7RRLLR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7RRLL : Cache := .node [15, 240, 4369, 8738, 12066, 20292, 63624, 64716] (limbs64 [12200799622922447635, 6422991386091918661, 17277793964436916854, 14397875844141578481, 236491872]) root7RRLLL root7RRLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RRLL_ok : root7RRLL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7RRLLL_ok root7RRLLR_ok
def root7RRLRL : Cache := (.node [15, 240, 4369, 8738, 20292, 63624, 64648] (limbs64 [4994857690923336468, 3032351512925590629, 4938529772602297433, 9440824756070289698, 14781665037854194257, 6949479815607915616, 3487617361144793648, 325805637241930]) (.node [15, 240, 4369, 8738, 20292, 62464, 64648] (limbs64 [1527094434102676498, 1372624382422238565, 1162212382900564515, 17888449179806733352, 1450847554303757238, 726548764583660554, 9586498091720067212, 319810]) (.node [15, 240, 4369, 8738, 20292, 35976, 64648] (limbs64 [5027232226308924178, 5477268650733081957, 1162212382907862102, 2553576450134905896, 15988431242734124048, 7930874405754910538, 9586498646878487173, 450882]) .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 20292, 64716, 65416] (limbs64 [17938403946915046164, 6075683878524980293, 14379477568221509223, 2559326741653938627, 17420943315055180017, 5787375967276012664, 1524737457451769404, 1242346]) (.node [15, 240, 4369, 8738, 20292, 64648] (limbs64 [4972935322911633426, 3542796297651293285, 1234272725435700812, 3372000967818482760, 1576471670560659492, 22973454]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RRLRL_ok : root7RRLRL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7RRLRR : Cache := (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 63624, 64250] (limbs64 [4997072497654107149, 9441130908264797541, 15852289]) (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 63624, 64170] (limbs64 [10765100146242186766, 406039092226491178, 3353593743]) (.node [15, 1024, 3840, 4369, 8738, 8946, 17476, 63624, 63736] (limbs64 [9968275924187941898, 17382292603383654933, 120]) .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 63624, 65416] (limbs64 [7301735130899876877, 1082444352654248490, 66184159]) (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 63624, 64716] (limbs64 [3614794484984450060, 16577476047672793415, 6341091]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RRLRR_ok : root7RRLRR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7RRLR : Cache := .node [15, 240, 4369, 8946, 12066, 17476, 20292, 63624] (limbs64 [6456625118113429012, 4985813166246408204, 9731735264985568337, 11801559549710184931, 266792609872]) root7RRLRL root7RRLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RRLR_ok : root7RRLR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7RRLRL_ok root7RRLRR_ok
def root7RRL : Cache := .node [15, 240, 4369, 8738, 17652, 20292, 63624, 65416] (limbs64 [11985477629924642323, 6208779058228839701, 14089245428544021132, 14406953352362731761, 253269088]) root7RRLL root7RRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RRL_ok : root7RRL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7RRLL_ok root7RRLR_ok
def root7RRRLL : Cache := (.node [15, 3840, 4369, 8738, 8946, 17476, 63624, 64716, 64764] (limbs64 [2551947024577334283, 272410618237395594]) (.node [15, 3840, 4369, 8738, 8946, 17476, 63624, 63736, 64764] (limbs64 [9968275923135106058, 135960819070771861]) (.node [15, 3840, 4369, 8738, 8946, 17476, 63624, 63656] (limbs64 [9973831232457083920, 6419040839574834211, 10671439305736003240, 1742955113288558360, 10094832278338337164, 1046577921]) .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8738, 8946, 17652, 20292, 63624] (limbs64 [11990065832203122964, 5850762678990286860, 9731735234599085910, 18158952531883479523, 271087577169]) (.node [15, 3840, 4369, 8738, 8946, 17476, 63736, 64170] (limbs64 [10012674653508708626, 6419040839483495692, 3585858222829368942, 8813652805131449648, 25364220]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RRRLL_ok : root7RRRLL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7RRRLR : Cache := (.node [15, 3840, 4369, 8946, 17476, 63624, 63656] (limbs64 [11703320664903975699, 6072280616209492618, 2469249328873822550, 5873543338768222801, 6975199537950759994, 3485910919100567188, 5335747760757113674, 1274558383628]) (.node [15, 3840, 4369, 8946, 17476, 61472, 63656] (limbs64 [3470740828313701394, 1372548576284674726, 3485927949333592355, 1738470270269652992, 872119333062165004, 436057654004091908, 4268903579833647491, 313299]) (.node [15, 3840, 4369, 8946, 17476, 34984, 63656] (limbs64 [11712337758692643602, 5477268673243998912, 3485927949336087653, 1396115884486426624, 15695697376159401480, 7784489686621337162, 5795020118549381507, 444763]) .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8946, 17476, 63736, 64170] (limbs64 [17434711940598731540, 5482292024049550634, 14379477538120751446, 2560024929994166723, 17854880323579181297, 5778368750975597864, 898740707144911420, 1242084]) (.node [15, 3840, 4369, 8946, 17476, 63656] (limbs64 [255199282327711762, 2528081155557248012, 3539974992867509554, 40638515542229064, 995506902043072939, 247857934]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RRRLR_ok : root7RRRLR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7RRRL : Cache := .node [15, 3840, 4369, 8946, 12066, 17476, 17652, 63624] (limbs64 [9972475262388138259, 4978087940406981132, 14089245436525631057, 5900779353948825841, 17451771181176]) root7RRRLL root7RRRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RRRL_ok : root7RRRL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7RRRLL_ok root7RRRLR_ok
def root7RRRRL : Cache := (.node [79, 240, 3840, 4369, 8738, 17476, 63624, 63736] (limbs64 [3073860730011186706, 6074269073390502811, 9341458546625716852, 1202957696824204312, 67687876108]) (.node [79, 240, 3840, 4369, 8738, 17476, 63624, 63695] (limbs64 [10758006097069930005, 2525545572326917544, 9876580497571983664, 9335621421332990223, 120604124323]) (.node [79, 240, 3840, 4369, 8738, 17476, 63624, 63688] (limbs64 [4981977438402008595, 5523711137697303707, 7548189186278644052, 2432087345348505680, 30149064728]) .leaf .leaf) .leaf) (.node [240, 527, 3840, 4369, 8738, 17476, 63624, 63736] (limbs64 [9973033315726502163, 7950563379455085610, 13890949605700570228, 3792812701291270225, 1057623064]) (.node [79, 240, 3840, 4369, 8738, 17476, 63624, 64170] (limbs64 [4977924517807918099, 3536355030817591707, 6974120971277261132, 16476826666026932281, 23865727016]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RRRRL_ok : root7RRRRL.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7RRRRR : Cache := (.node [240, 2560, 2575, 3840, 4369, 8738, 17476, 63624, 64170] (limbs64 [6420809347547003148, 603615225130]) (.node [240, 527, 3840, 4369, 8738, 17476, 63624, 64170] (limbs64 [9973023478440655121, 10117920700620364194, 8084070739031140518, 4119201581270215736, 5967578634]) (.node [240, 527, 3840, 4369, 8738, 17476, 63624, 64143] (limbs64 [7445608296266463509, 3471733550034868618, 1229386656569251378, 5120060617021006151, 2289098857]) .leaf .leaf) .leaf) (.node [240, 2575, 3840, 4369, 8738, 17476, 63624, 64170] (limbs64 [11703250329596066065, 10111014553115761420, 8134631530548865190, 13757919609047608]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RRRRR_ok : root7RRRRR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
def root7RRRR : Cache := .node [240, 527, 3840, 4369, 8738, 17476, 63624, 64136] (limbs64 [7427356258664556819, 6220620090657475722, 13891074954321366122, 4738076039783444481, 10972969000]) root7RRRRL root7RRRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RRRR_ok : root7RRRR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7RRRRL_ok root7RRRRR_ok
def root7RRR : Cache := .node [15, 4369, 8946, 12066, 17652, 20292, 34952, 61440] (limbs64 [10766511060796375830, 7467620246099452584, 1353504905904532123, 363125229643597582, 544405832854000615]) root7RRRL root7RRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RRR_ok : root7RRR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7RRRL_ok root7RRRR_ok
def root7RR : Cache := .node [15, 3840, 4369, 8738, 8946, 17476, 20292, 63624, 63736] (limbs64 [3057476813091310603, 16422078097816652364, 1009]) root7RRL root7RRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7RR_ok : root7RR.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7RRL_ok root7RRR_ok
def root7R : Cache := .node [15, 240, 4369, 8738, 8946, 17476, 20292, 63624, 65416] (limbs64 [1560952441427332107, 16419927447487286341, 1]) root7RL root7RR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7R_ok : root7R.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7RL_ok root7RR_ok
def root7 : Cache := .node [15, 240, 3840, 4369, 8738, 17476, 61472, 63656, 64170] (limbs64 [10742083794307540235, 1730642211837346]) root7L root7R
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root7_ok : root7.inspect (nodeTestFields targets 6 root6 (fun tag ws => ExtraPrice.blended tag 6 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root7L_ok root7R_ok
theorem rootSafe7 : knownSafe targets 7 root7 := certifiedNodeFields targets (nonconstantList _ (by decide +kernel)) 6 _ _ rootSafe6 _ (fun t w => ExtraPrice.blended_ok t _ w) root7_ok
def root8LLLL : Cache := (.node [15, 32, 240, 3840, 4369, 8738, 17476, 34952, 62464] (limbs64 [11136387239771384342, 9949526299720885013, 1432928325335125141, 14517938855880966273, 5156374132360474468, 15]) (.node [15, 32, 240, 1024, 4369, 8738, 20292, 34952, 61440] (limbs64 [8524242087454598427, 1556673319980503946, 11713417535471651909, 8684925906166851750, 17325848059519989840, 8714667344384494616, 7736]) (.node [15, 32, 240, 1024, 3840, 4369, 8738, 17476, 63624] (limbs64 [5519878375600287761, 9977273256707820650, 2896311020200180117, 898521317782134292, 8116143370]) .leaf .leaf) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 20292, 63624] (limbs64 [9955791143746924561, 13378121110551950954, 16204483103452866982, 1448558882280376846, 724086482914083590, 17517766909347717]) .leaf .leaf)) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624, 63656] (limbs64 [870224511621096720, 11135829727540710469, 10664787803625234594, 449357415914251524, 9440736759102654439, 81635251971009]) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 35976, 61440] (limbs64 [14153294256395792405, 7299256175178386501, 1014403690028841365, 8018818497675043719, 1089374646234570913]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8LLLL_ok : root8LLLL.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := by decide +kernel
def root8LLLR : Cache := (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624, 65416] (limbs64 [4981846557384374289, 12145199023792999445, 8138500986459961757, 2622921142147041828, 2178749231584938314, 65262223]) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624, 64716] (limbs64 [1552699549807211025, 11716829568637027603, 8687940140999144995, 2101054131115870748, 2178749300111516956, 31712778]) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624, 64170] (limbs64 [12147769681975308562, 9973822889483060501, 10503387250589014946, 8084067956042374264, 3481548472566750220, 3871]) .leaf .leaf) .leaf) (.node [15, 32, 3840, 4369, 8946, 17476, 20292, 34952, 61440] (limbs64 [1543261533923709721, 11697620658629544566, 11995717301154158504, 1743002489648433321, 1452676828321679272, 2178740361143750428, 4056139662]) (.node [15, 32, 1024, 3840, 4369, 8946, 17476, 34952, 61440] (limbs64 [4981879505264405019, 3068469853616126092, 6075722249838161228, 8324637936059898198, 3594930100154335312, 8669609339681248832, 7736]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8LLLR_ok : root8LLLR.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := by decide +kernel
def root8LLL : Cache := .node [15, 32, 240, 3840, 4369, 8738, 17476, 63624, 63736] (limbs64 [1560651382957405202, 11135796643638756757, 16277001972873588386, 1746907673444367432, 898522980035731252, 9502]) root8LLLL root8LLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8LLL_ok : root8LLL.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root8LLLL_ok root8LLLR_ok
def root8LLRL : Cache := (.node [15, 160, 240, 3840, 4369, 8738, 17476, 63624, 64170] (limbs64 [5017612010667766034, 5488220001865635178, 10503387250656123816, 6931571745574632504, 2034028070033360844, 695030056732]) (.node [15, 64, 240, 3840, 4369, 8738, 17476, 63624, 63736] (limbs64 [3031920958765397012, 5523828860449426086, 9335429492977071700, 11746389509656342979, 17421021594815043825, 17349572693112]) (.node [15, 64, 240, 3840, 4369, 8738, 17476, 63624, 63688] (limbs64 [4984067010568017429, 2527377732938206363, 9302653021065925708, 15096914860494151746, 4882189097796952224, 64928643120]) .leaf .leaf) (.node [15, 64, 240, 3840, 4369, 8738, 17476, 63624, 64170] (limbs64 [5011426680516243732, 5481877054575192219, 9335433959861032281, 9278403754474377667, 3585078381111941233, 8940001259685869680, 60]) .leaf .leaf)) (.node [15, 240, 512, 3840, 4369, 8738, 17476, 63624, 64136] (limbs64 [7428117235881302293, 2527377707218717834, 9230594344546358865, 181021447316168706, 9494167577587998881, 21979494640]) (.node [15, 240, 512, 3840, 4369, 8738, 17476, 63624, 63736] (limbs64 [1407976370793214996, 6218437634720441898, 14343436672363689573, 6973405186973823424, 4125932265694574832, 8660950706114280960, 252]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8LLRL_ok : root8LLRL.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := by decide +kernel
def root8LLRR : Cache := (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 34984, 61440] (limbs64 [14165339336400973844, 10117923113037212298, 9731736885904193946, 14880317700782817379, 4113524054299752]) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 34952, 61472] (limbs64 [7648126127512491285, 7299230485717337484, 5550549660964234, 14392103695824674816, 1064977199905142624]) (.node [15, 240, 1024, 3840, 4369, 8738, 8946, 17476, 63624] (limbs64 [4975505770641879057, 13372746835655285078, 13898640094239151185, 1641826637409356302, 735344926858061062, 9636467561449349]) .leaf .leaf) .leaf) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624, 64170] (limbs64 [3065909023880900881, 9972466092139169059, 8111479388695738779, 2046478119653023300, 2178749300136675146, 31712778]) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624, 63736] (limbs64 [9953820546267739153, 10760309153026827541, 8138500986459944558, 3697051652082438692, 2178749231584814354, 77842575]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8LLRR_ok : root8LLRR.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := by decide +kernel
def root8LLR : Cache := .node [15, 240, 512, 3840, 4369, 8738, 17476, 63624, 64170] (limbs64 [9965378572750549268, 1416536311494108578, 9335429561814772305, 16195381891628065219, 17433301132437381233, 4156657253496]) root8LLRL root8LLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8LLR_ok : root8LLR.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root8LLRL_ok root8LLRR_ok
def root8LL : Cache := .node [15, 32, 3840, 4369, 8946, 17476, 63624] (limbs64 [10776064309190717462, 9977175674480559016, 2051769332560645282, 1016749295399061251, 9692624066484134087, 16358484649891607011, 1]) root8LLL root8LLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8LL_ok : root8LL.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root8LLL_ok root8LLR_ok
def root8LRLL : Cache := (.node [15, 240, 1024, 4369, 8738, 20292, 63624] (limbs64 [5515313508266536982, 5856100518717948826, 2065367337771217270, 1011683123775390350, 4793268388756578631, 9495001016797032929, 1]) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624, 65416] (limbs64 [11119690142236473362, 7301544639198471050, 16277001972877991308, 6940297469877695560, 1524734434472168400, 1310]) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624, 64716] (limbs64 [9966768637629624850, 6062712628353706650, 10503387250584610709, 2908941640580109424, 3481548472564653076, 3871]) .leaf .leaf) (.node [15, 240, 1024, 4369, 8738, 8946, 20292, 34952, 61440] (limbs64 [1541854160197788441, 10111796137399252549, 12151431258948316070, 1797116053921054889, 13001994933967461388, 2176409538763656971, 4056139662]) .leaf .leaf)) (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 17652, 34952, 61440] (limbs64 [271506368525112593, 10120944517504117267, 26950081176248]) (.node [15, 240, 1056, 3840, 4369, 8738, 12066, 17476, 34952, 61440] (limbs64 [272584760641006096, 8423650614907118357, 106347561912]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8LRLL_ok : root8LRLL.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := by decide +kernel
def root8LRLR : Cache := (.node [15, 240, 3840, 4369, 8224, 8738, 17476, 63624, 63736] (limbs64 [1416536194881549330, 11135796682301981964, 10512039835931668130, 8084098252793592936, 4339484201579257652, 2550686387206]) (.node [15, 240, 3072, 3840, 4369, 8738, 17476, 63624, 64716] (limbs64 [9966768637629624850, 10097937893538146965, 10503387250651719578, 8710458141299348592, 2033463885301094420, 695030056732]) (.node [15, 240, 2560, 3840, 4369, 8738, 17476, 63624, 64170] (limbs64 [5522014590396133654, 12145158342127717514, 1637526472565156433, 1084879818021111566, 9479529793860002759, 5302658]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 34952, 62464] (limbs64 [2528080907982875158, 10775537008711915077, 2297619453926519308, 9625076931538174081, 14701169428103476446, 16449264731038478819, 16022097]) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 20292, 63624] (limbs64 [6437408764416225297, 6075841506223884918, 8138500988608096678, 1475159643360790076, 2178749294633717510, 10167461272136959247, 4176618438]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8LRLR_ok : root8LRLR.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := by decide +kernel
def root8LRL : Cache := .node [15, 240, 1056, 3840, 4369, 8738, 17476, 34952, 61440] (limbs64 [13874634027959649045, 5488220485057931845, 9304076408732355173, 16249839819343552576, 5810076856417272227, 4057920302964549724, 532]) root8LRLL root8LRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8LRL_ok : root8LRL.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root8LRLL_ok root8LRLR_ok
def root8LRRL : Cache := (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 64716] (limbs64 [5011403590773436946, 7447078610953899043, 16267995323562104182, 17933795372545355896, 3630079299338313276, 445962952450215705, 31704972]) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 64170] (limbs64 [1555414830696081682, 6424961361597571978, 16268065142669420645, 8133923970637773936, 4463315325064250892, 1458173016067772190, 14706518193422435855, 967]) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 63736] (limbs64 [3055116355734644242, 8527006604148116549, 16268065142667908490, 1743029977455671416, 4357481074458041788, 2165132948033081118, 10089805311182571402, 4039]) .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 64250] (limbs64 [1541652239182393622, 248916589102664773, 1709576296720652630, 11891206332940043429, 15169564541825696321, 1014546656]) .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 17652, 63624] (limbs64 [10780058697142104337, 7955479456341735436, 8134032571205524891, 1452641643077246012, 1890430270356754186, 1086559900255111055, 17766976060498757]) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 65416] (limbs64 [1532669785480558610, 7302963431415087956, 16268065142551980189, 8138448070332004472, 17904273502661188156, 2031150651362578300, 65259278]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8LRRL_ok : root8LRRL.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := by decide +kernel
def root8LRRR : Cache := (.node [15, 240, 3840, 4369, 8738, 16448, 17476, 63624, 63736] (limbs64 [5019282691098342422, 10775508802298285142, 1633015124194120716, 10312843373570049161, 14091515003873633207, 6353443]) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 65416] (limbs64 [9966831027813546001, 11144274122876062755, 8710458414014511517, 34025432182364728, 2178749300044447755, 1089374546932519616, 15829318]) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 64716] (limbs64 [4977968540677763601, 8531957986138065955, 8133997661711277467, 4260503395540802108, 10964146273137430302, 4502540044464277391, 33245073023750]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 64170] (limbs64 [4983949884652908817, 7955505982147464211, 8133997661711481243, 4573666971780964412, 2178749300045975066, 10313014794562815247, 14379739160775225287, 3]) (.node [15, 240, 3840, 4369, 8738, 17408, 17476, 63624, 65416] (limbs64 [2545743342509684754, 7300692517963065868, 10512039835936071052, 8714997195890899048, 4339484201578728400, 346332237642]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8LRRR_ok : root8LRRR.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := by decide +kernel
def root8LRR : Cache := .node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 63736] (limbs64 [1552091557728220177, 8533943725794657100, 8134032571205655963, 3776499169834638396, 2178749231584627230, 4476059605075199887, 14379461688733827871, 15]) root8LRRL root8LRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8LRR_ok : root8LRR.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root8LRRL_ok root8LRRR_ok
def root8LR : Cache := .node [15, 240, 3840, 4369, 8738, 8946, 17476, 35976, 61440] (limbs64 [10107700595621900309, 10765057562934408725, 1017781390844953529, 6790314579902710663, 9297415392234344897, 13962362853516284736, 61866]) root8LRL root8LRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8LR_ok : root8LR.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root8LRL_ok root8LRR_ok
def root8L : Cache := .node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624, 64648] (limbs64 [9953823061688740369, 10116581378843480981, 644051307641984154, 1453062380327602836, 593384781086393610, 8510393217709061]) root8LL root8LR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8L_ok : root8L.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root8LL_ok root8LR_ok
def root8RLLL : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 63736] (limbs64 [3065283440087004178, 8533851427164193612, 16268065142567708314, 7841298324322400376, 2916346719330246194, 1743029360400929054, 3787687429]) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 34952, 61472] (limbs64 [1381000009142768916, 12151351274118941302, 13835092868777960120, 2542144576724566019, 17430030875111463157, 2950952722324397176, 237]) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 65416] (limbs64 [1532652193042855953, 7955481655079732069, 8134032571205466525, 4496946150851288124, 2178749298962239260, 4575160774223366031, 31028735681286]) .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 34984, 61440] (limbs64 [3056470884166152212, 11716761037287557750, 9731750653994459833, 4865169654091260355, 9242372948367126576, 9287517121367124083, 233]) .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 64716] (limbs64 [3051736631238415891, 6075651264540382021, 14107259934107924074, 5904156495659167969, 8669609083106104367, 3481547785370541628, 1745268969486913311, 1541]) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 64170] (limbs64 [9965386269331943698, 11198853208128949267, 16267995323580393894, 17357325445420037240, 4346239601020444409, 1743026036085771284, 4058236421]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8RLLL_ok : root8RLLL.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := by decide +kernel
def root8RLLR : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 64648] (limbs64 [2528021623549356564, 10116513042936206730, 4648060724936707302, 2325551798158901377, 13880448111663646736, 2904999185381650728, 17594385760277301780, 8651450346129982730, 9586496935296280837, 2]) (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 63656] (limbs64 [3031878620820116756, 11126710028278212677, 108151136758539020, 1688850063171648, 3485998880085770240, 1995216412331084824, 16848618769390633996, 8360950438924728906, 11934890960143565187, 29]) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 65484] (limbs64 [6424971234615161366, 5888641926735480083, 1709584066584930900, 10240099407786132645, 14016080087289471314, 824766945]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 62464, 64648] (limbs64 [2561498536983801876, 10775536617334123011, 4648060411266141369, 2324003685786992769, 1906362418906278864, 2904999066725914081, 3470094436799941140, 8810272699986347016, 9617461057420216509, 2]) (.node [15, 240, 3840, 4369, 8738, 17476, 61472, 63656] (limbs64 [5481877544706060307, 11126782419219387651, 4612108482351664313, 12682136550676109344, 1742999440035548187, 871481990392776204, 301758974696346018, 248837177557942530, 2134555508554621149]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8RLLR_ok : root8RLLR.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := by decide +kernel
def root8RLL : Cache := .node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 65416] (limbs64 [1537689084473661715, 6075641393549298826, 14107259934427683434, 16281434658308651233, 8714959247244934264, 4350573738376240700, 1746403734205924638, 1541]) root8RLLL root8RLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8RLL_ok : root8RLL.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root8RLLL_ok root8RLLR_ok
def root8RLRL : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64136] (limbs64 [7297409348569225494, 10099888774935284874, 4442411162487821224, 10093169608981890185, 14089250301437666052, 16808713770542059616, 17339850376573364336, 4089799541003263072, 3486050422899871352, 2546429562056]) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 63736, 64250] (limbs64 [7283319006715704340, 5488203035800085130, 326816205412128424, 13998961472559440163, 17430128506412218593]) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 63688] (limbs64 [11683333919852549654, 17765688228818652163, 4443252306113505322, 10093169608981890185, 14089250370157142788, 16359188328540557408, 13971066046079314032, 6985507184550253640, 10680499697112008220, 832708250648]) .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 63736, 64764] (limbs64 [11106875119463953426, 9967675530862209539, 16222815269518995106, 4067246912554280008, 2078001274396]) .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64170, 65450] (limbs64 [7677595178019189010, 5856133154064402956, 10503032636530334632, 4103028864825702696, 2077749975068]) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64170, 64250] (limbs64 [3047849545965105428, 9949309631086307477, 9550188371736680866, 9350473503404085539, 17429430062857091185]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8RLRL_ok : root8RLRL.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := by decide +kernel
def root8RLRR : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64716, 65484] (limbs64 [1552636876419691028, 5846530633769511508, 9550188290166384522, 9350463805172347171, 17429430062857091185]) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64716, 64764] (limbs64 [10758127623166685714, 11135829668787406092, 10503032636542690210, 8678860633822500344, 265951996808732]) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64648] (limbs64 [10748514839175693072, 10117975529674052490, 2614499160053335706, 1310680262476433682, 7572856822648915109, 5946174401410073542, 16359190527563841697, 8179599082007836784, 4089799749309832488, 27286183957239956]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 65416, 65484] (limbs64 [4981909229541783572, 7661795060166793809, 326816335119886476, 14088540127983362339, 5900788116018182737]) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 65416, 65450] (limbs64 [7283248735806224402, 10117975562121188611, 16222815269540175272, 4067246912554280008, 265984623975964]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8RLRR_ok : root8RLRR.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := by decide +kernel
def root8RLR : Cache := .node [15, 240, 3840, 4369, 8738, 17476, 63624, 64250] (limbs64 [5515876153275183384, 1372650457535255909, 11202262453115712581, 2614499160053331129, 1019089572640197650, 9731769063471890823, 5120905245409557377, 16448138827817578722, 64115336625021120]) root8RLRL root8RLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8RLR_ok : root8RLR.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root8RLRL_ok root8RLRR_ok
def root8RL : Cache := .node [15, 240, 3840, 4369, 8738, 17476, 63624, 63656] (limbs64 [9973954345929343760, 10758019873329464588, 2614499160053335720, 1310680262476433682, 885533574770574501, 4721758335659000582, 16808713770589798793, 8179599082007836784, 6985192724309220648, 83441403889588272]) root8RLL root8RLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8RL_ok : root8RL.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root8RLL_ok root8RLR_ok
def root8RRLL : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 64716, 65416] (limbs64 [2541461111190385173, 1370092826256280714, 1021676776430457932, 9731746873532867463, 2398042669307191587, 5809998176739423224, 5796664624461790328, 88715234844200]) (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 64170] (limbs64 [1552099915746046229, 2525414397482191941, 1021676798528484974, 5120060855105479559, 6973699890715615682, 16274744130118055984, 4103029706773642736, 54854777246760]) (.node [15, 240, 3840, 4369, 8738, 17476, 63656] (limbs64 [5481877544706109459, 11130200376507241731, 2306265378648689849, 8155673678819641377, 4048842449249242136, 3463321227261838856, 31725815668]) .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 64648] (limbs64 [11106724765697241107, 10775555235964594828, 2396056994656226489, 8155814437782308929, 2904999734710768672, 3470094436799941140, 2940602232]) .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 20292, 63624, 64716] (limbs64 [4978155825963139860, 3606436184518315176, 14343466363539580753, 14089245671189176803, 5873686245317306513, 8124919799523196410, 4407038196173892152, 10969731443206885150, 10240121716378683276, 18]) (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 63624] (limbs64 [7297331220713828884, 13378112516319520298, 9731783643579968103, 14096141610550096355, 3486849953949053009, 8718374620556311672, 4064587328059148860, 449366355941887774, 945259461946278538, 13103046]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8RRLL_ok : root8RRLL.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := by decide +kernel
def root8RRLR : Cache := (.node [15, 240, 3840, 4881, 8738, 17476, 63624] (limbs64 [11704331261049436437, 1383214229629602325, 9450144826381325393, 1336172898954544066, 16232385972637549026, 90426606624329809, 450891873214151724]) (.node [15, 240, 3840, 4433, 8738, 17476, 63624] (limbs64 [11335862924354188821, 2535831170643023402, 9450162431823862092, 1336172898954527682, 11619791757605662818, 5855034129725552800, 293265886257484830]) (.node [15, 240, 3840, 4369, 8946, 17476, 63624, 64170] (limbs64 [9956044418204500756, 3534384873752782164, 14343468532310300229, 14089245473632739811, 17157590394573973649, 8715768172560265312, 10698573358654429708, 1452437757258862366, 5484984608728781452, 123846]) .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 12066, 17652, 20292, 34952, 61440] (limbs64 [4975463581649011479, 3072191184222385770, 13882529038342186800, 435856174991478299, 16293483011559900933, 14343714384250009777, 3]) (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 63624] (limbs64 [9947423547650863381, 3470765246316456349, 10249533760493414993, 9731913999299232711, 6973699899370561987, 17429922888811833392, 8714645356463012984, 4571418884372897320, 1458173359643856650, 3253706508]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8RRLR_ok : root8RRLR.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := by decide +kernel
def root8RRL : Cache := .node [15, 240, 3840, 4369, 8946, 12066, 17476, 63624] (limbs64 [9972469399640338708, 12149153035766502668, 9731783591919703621, 15458339665852035555, 17429994400288108769, 8718444967826689048, 4046574018223873596, 2178749325276974878, 723443811671590799, 16240518]) root8RRLL root8RRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8RRL_ok : root8RRL.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root8RRLL_ok root8RRLR_ok
def root8RRRL : Cache := (.node [15, 240, 4369, 8946, 12066, 17476, 20292, 34952, 61440] (limbs64 [11135808446443881239, 3073885510380686425, 13882800616806368560, 723981066746400283, 9586497266498389902, 14343435091116679495, 3]) (.node [15, 240, 4369, 8738, 20292, 35976, 61440] (limbs64 [3464189394302018325, 270346154168716881, 1019450901407222826, 9728087544215749511, 10312695667589767298, 14574354860860254368, 272330899197662688]) (.node [15, 240, 4369, 8738, 20292, 34952, 62464] (limbs64 [3464189128014045974, 275112195438058065, 2712973800530269227, 9879231169795704705, 16036221061090632640, 11656024050981466612, 15538477016015825143, 3]) .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8738, 8946, 17476, 63624, 63736] (limbs64 [3065533704442809364, 1514232382672413521, 14379497354446133590, 14089270762388120003, 2170954437692518625, 8710457724671505439, 2898332320820841020, 474038091196533790, 1101759548997846538, 518470]) (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 63624] (limbs64 [7297336642995155220, 13304348438489599125, 14379498204629979413, 14089233378992775619, 5791989275754625249, 8714996920835773544, 2916357164690775564, 450220261422239518, 10093759154996019855, 66577159]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8RRRL_ok : root8RRRL.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := by decide +kernel
def root8RRRR : Cache := (.node [15, 3840, 4369, 8946, 17476, 34984, 61440] (limbs64 [14162747856213775126, 3090055978613842538, 2722510851950548300, 7943353870288654, 11317217660572287623, 7098103024996856142, 12052649705323913264, 3]) (.node [15, 3840, 4369, 8946, 17476, 34952, 61472] (limbs64 [10112322941347435285, 270327129424110186, 9233884685104794666, 13837619919122965447, 17608384975355785699, 3567345144451332145, 267792506097634328]) (.node [15, 3840, 4369, 8946, 12066, 17476, 17652, 34952, 61440] (limbs64 [9947443067825554199, 13302337326584075606, 11344118144756422114, 726338350956875291, 1083745150488004357, 14343714384250524647, 3]) .leaf .leaf) .leaf) (.node [240, 527, 3840, 4369, 8738, 17476, 63624] (limbs64 [7445659737089767701, 1401821304584743562, 9450144826380670514, 9407467753045000902, 11729349373268083139, 126455403643293776, 450820946494362660]) (.node [79, 240, 3840, 4369, 8738, 17476, 63624] (limbs64 [12005343253564421653, 2573958972548229189, 370889003241851953, 5120040874903978311, 11619791757605613923, 5891062926744508640, 293194959536395294]) .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8RRRR_ok : root8RRRR.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := by decide +kernel
def root8RRR : Cache := .node [15, 3840, 4369, 8738, 8946, 17652, 20292, 34952, 61440] (limbs64 [7297337470413832983, 1560614183546457254, 13880809208294035760, 723998658932444699, 10312741876513621902, 14343716566093308226, 3]) root8RRRL root8RRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8RRR_ok : root8RRR.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root8RRRL_ok root8RRRR_ok
def root8RR : Cache := .node [15, 240, 4369, 8738, 17476, 20292, 63624, 65416] (limbs64 [1532905398339374100, 3027448695555691426, 14379495225035234644, 14503576639338766787, 15033375710951010529, 8714996923110144104, 2893739660751609492, 2178722705804790814, 10312746692776641268, 18]) root8RRL root8RRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8RR_ok : root8RR.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root8RRL_ok root8RRR_ok
def root8R : Cache := .node [15, 240, 3840, 4369, 8738, 17476, 63624, 65484] (limbs64 [10135434704988664344, 2528104940044655185, 12224631370415639124, 2614499160053330617, 1019212717942508562, 10249691790142066567, 14090663808990241220, 9440564126854726017, 6648848251121]) root8RL root8RR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8R_ok : root8R.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root8RL_ok root8RR_ok
def root8 : Cache := .node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 64716] (limbs64 [6056367415618105873, 7467700753636656012, 8133997661711070826, 4407917666698887740, 1458173359665155610, 1016740911892333839, 12886791]) root8L root8R
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root8_ok : root8.inspect (nodeTestFields targets 7 root7 (fun tag ws => ExtraPrice.blended tag 7 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root8L_ok root8R_ok
theorem rootSafe8 : knownSafe targets 8 root8 := certifiedNodeFields targets (nonconstantList _ (by decide +kernel)) 7 _ _ rootSafe7 _ (fun t w => ExtraPrice.blended_ok t _ w) root8_ok
def root9LLL : Cache := (.node [15, 32, 240, 3840, 4369, 8738, 17476, 20292, 34952, 61440] (limbs64 [1390533407076582165, 12151351274118941302, 1022222171219223224, 5153533528106984327, 16196917926566580343, 5792692404881201201, 5832693438660622376, 4355246799201442876]) (.node [15, 32, 240, 1024, 3840, 4369, 8738, 17476, 34952, 61440] (limbs64 [11136315304124941079, 7299230886378751338, 16341513773154866570, 726232797840608802, 217875342344372879, 9404956469965644743, 2126585351696867]) .leaf .leaf) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624] (limbs64 [5481877544706109459, 7657550527152792323, 14087697423546227318, 16267994773665380577, 8705564657225436896, 4357479345649026620, 1458173359665120006, 1935]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root9LLL_ok : root9LLL.inspect (nodeTestFields targets 8 root8 (fun tag ws => ExtraPrice.blended tag 8 ws))=true := by decide +kernel
def root9LLR : Cache := (.node [15, 240, 512, 3840, 4369, 8738, 17476, 63624] (limbs64 [12208734419314931991, 8516353435684211221, 12152555011373616147, 2034634037838417454, 10311576393917630222, 4796063364483670215, 11619994072516194465, 17429642556634693856, 800]) (.node [15, 64, 240, 3840, 4369, 8738, 17476, 63624] (limbs64 [12005343253564421655, 13369551568465577258, 12223496549535851283, 2034634042669960750, 10307072863009736462, 16538069113429336258, 11619996353478807712, 17429642556634769632, 520]) .leaf .leaf) (.node [15, 240, 1024, 3840, 4369, 8738, 8946, 17476, 34952, 61440] (limbs64 [2528081540104979223, 10775537008711915077, 16341513920192850444, 531548871516950063, 15645008608614205317, 5153556221228523714, 16413244717735137761, 17429993850431895777, 15472]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root9LLR_ok : root9LLR.inspect (nodeTestFields targets 8 root8 (fun tag ws => ExtraPrice.blended tag 8 ws))=true := by decide +kernel
def root9LL : Cache := .node [15, 32, 3840, 4369, 8946, 17476, 34952, 61440] (limbs64 [14162747856213775133, 5540169207239775589, 5858393767470049795, 229341183742662228, 14343432890482811847, 7188170636745257059, 3594935790952282352, 8660917420117867640, 34042820374240268]) root9LLL root9LLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root9LL_ok : root9LL.inspect (nodeTestFields targets 8 root8 (fun tag ws => ExtraPrice.blended tag 8 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root9LLL_ok root9LLR_ok
def root9LRL : Cache := (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 20292, 34952, 61440] (limbs64 [4997049193311109908, 13378121407501359446, 9767804744081101282, 11583683882392809923, 15123301468653250800, 8714997200177599528, 1452500231379620924, 2177623399600655642, 519185876751]) (.node [15, 240, 1024, 4369, 8738, 20292, 34952, 61440] (limbs64 [3464189394302018333, 244813368515005009, 7724002795876273173, 10245356728923628174, 14343413100749906882, 11801416853723082915, 17429290669628205136, 8714960619941280808, 34042820290349624]) .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624] (limbs64 [1541652234887426068, 12129408771724840005, 14343458636604987065, 13891087098606313955, 3486849953949053153, 8660531792165866520, 898734086259808780, 1452438306993704734, 247311]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root9LRL_ok : root9LRL.inspect (nodeTestFields targets 8 root8 (fun tag ws => ExtraPrice.blended tag 8 ws))=true := by decide +kernel
def root9LRR : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624] (limbs64 [6216378339906941460, 11712301758430448780, 9731780279678751929, 14107259872130167267, 3594936336449665249, 8718374603376241688, 4355211330287110676, 1458178582345387806, 13769822350826701199, 31]) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624] (limbs64 [9966831193676968212, 11129596538276940835, 9731780409352860328, 4865874536277537251, 3486849945392673003, 8714996903791168632, 4357479622691195688, 2173119800707354398, 13725899058978047982, 7]) .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624] (limbs64 [1394149184958296085, 13378120867850372394, 1023348073363559505, 9767775670550782919, 11621414706231660995, 5900779349924391152, 8714997197861164072, 2904911793032727100, 50827038]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root9LRR_ok : root9LRR.inspect (nodeTestFields targets 8 root8 (fun tag ws => ExtraPrice.blended tag 8 ws))=true := by decide +kernel
def root9LR : Cache := .node [15, 240, 3840, 4369, 8738, 12066, 17476, 17652, 34952, 61440] (limbs64 [8522231906645115668, 13302108870041822681, 9731774795828062178, 6973698799930761699, 5810706768695945456, 8714996921003545640, 2916346032135544380, 2178749299507498266, 4056139662]) root9LRL root9LRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root9LR_ok : root9LR.inspect (nodeTestFields targets 8 root8 (fun tag ws => ExtraPrice.blended tag 8 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root9LRL_ok root9LRR_ok
def root9L : Cache := .node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624] (limbs64 [11106724765697241107, 7300662947104984140, 13927115949331548790, 16267994773665380577, 8710139008050140864, 1452500918489952788, 1458173359665120522, 1935]) root9LL root9LR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root9L_ok : root9L.inspect (nodeTestFields targets 8 root8 (fun tag ws => ExtraPrice.blended tag 8 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root9LL_ok root9LR_ok
def root9RLL : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 61440] (limbs64 [5481836815626048790, 1572222972411062984, 3756850803648400490, 1016749673354069774, 13943995521230290951, 6954968619278676064, 13853214851098767408, 9238926857969343952, 8033857598514]) (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 62464] (limbs64 [3570327286119111192, 6114045595866514723, 5858112246291728997, 317769723481765048, 2178730742757360922, 9592173095404372613, 14016743762513928514, 17240769063902835171, 553739959200394193]) .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 61440] (limbs64 [14133234910777600537, 3031997101612304917, 11138963545834022225, 8133997386834174664, 1175599757755554872, 726250140037743882, 291107180959056517, 455448630875160898, 10306212286027552655, 7]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root9RLL_ok : root9RLL.inspect (nodeTestFields targets 8 root8 (fun tag ws => ExtraPrice.blended tag 8 ws))=true := by decide +kernel
def root9RLR : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64716] (limbs64 [1552699616077214227, 9966785985961618004, 16413102972577751706, 16267994773665116385, 639937347682448456, 4357480595225255678, 1449166160410414878, 1089374650016925578]) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64170] (limbs64 [3065909159591801107, 7300637414372255850, 16413102965115298442, 16267994773665116385, 8714961189024445512, 4357498650546150840, 2173075270289297182, 66490151937551]) .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 65416] (limbs64 [4993404651568822291, 7661795058799764817, 16395088575195883660, 17420916278271963377, 8525846011498870896, 34042819292109108, 1025827795437588253, 1087687428222945162]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root9RLR_ok : root9RLR.inspect (nodeTestFields targets 8 root8 (fun tag ws => ExtraPrice.blended tag 8 ws))=true := by decide +kernel
def root9RL : Cache := .node [15, 240, 3840, 4369, 8738, 17476, 63624, 63736] (limbs64 [7317262059287475219, 6074276190151680650, 16395088565478795413, 17420916278271963377, 8570882007772575856, 4066998829236231740, 1449166160410414878, 277595579205135]) root9RLL root9RLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root9RL_ok : root9RL.inspect (nodeTestFields targets 8 root8 (fun tag ws => ExtraPrice.blended tag 8 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root9RLL_ok root9RLR_ok
def root9RRL : Cache := (.node [15, 240, 3840, 4433, 8738, 17476, 34952, 61440] (limbs64 [2536026138208347672, 9966794306130087067, 13306345078454986961, 3177483342182561992, 449261008945449738, 9476180719554445955, 6956383656119149511, 4649842388635234785, 17429994357405808689, 1981960]) (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 34952, 61440] (limbs64 [7316880499306332952, 11119715636527584277, 13302959682324083368, 4067016423041291712, 2033499347026906630, 9441300158980802191, 14379745362978038086, 13925848072081437155, 17853326168258539745, 7562075695570893944, 2893617614860194836, 2178743733768359452, 4058220431]) .leaf .leaf) (.node [15, 240, 3840, 4881, 8738, 17476, 34952, 61440] (limbs64 [6066669519592708377, 3090160535779191150, 12001078528439358277, 1779066724259775672, 1186841307906771500, 737495574294725382, 723412852994638479, 544662963946119520, 16413233731885084993, 507390193]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root9RRL_ok : root9RRL.inspect (nodeTestFields targets 8 root8 (fun tag ws => ExtraPrice.blended tag 8 ws))=true := by decide +kernel
def root9RRR : Cache := (.node [79, 240, 3840, 4369, 8738, 17476, 34952, 61440] (limbs64 [12170569206924006936, 921189075384609435, 12223425046784320394, 896253439850658001, 444844881727655434, 1016709778872811907, 9729193651695870151, 13988757806813565379, 16190518236214749408, 1904752]) (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 34952, 61440] (limbs64 [10748458452436913176, 9973877584500707653, 14442594688419501474, 4066998694498424290, 2033930355266224924, 9591000451124545422, 14379745362978120002, 16413328289885122659, 16267707204163621105, 8692127332550196344, 898522841481158204, 2179171443253153564, 4058220479]) .leaf .leaf) (.node [240, 527, 3840, 4369, 8738, 17476, 34952, 61440] (limbs64 [15660225612323465496, 920038844486290023, 12152555032846406469, 1447960618433984738, 592346841568710154, 10016006056077133571, 9729193651427950914, 13988194856860668355, 16190447867469523168, 1900656]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root9RRR_ok : root9RRR.inspect (nodeTestFields targets 8 root8 (fun tag ws => ExtraPrice.blended tag 8 ws))=true := by decide +kernel
def root9RR : Cache := .node [15, 240, 4369, 8738, 12066, 17476, 20292, 34952, 61440] (limbs64 [6419090736201600024, 11716754147353392778, 12005923062570560230, 4066998694498424232, 2033420181870939828, 9590991654494652302, 14379745362978120002, 16413233731885326819, 17420629816872030449, 8714818529370455160, 17904332737767677500, 2167481436163509788, 4058220421]) root9RRL root9RRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root9RR_ok : root9RR.inspect (nodeTestFields targets 8 root8 (fun tag ws => ExtraPrice.blended tag 8 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root9RRL_ok root9RRR_ok
def root9R : Cache := .node [15, 240, 3840, 4369, 8738, 17652, 20292, 34952, 61440] (limbs64 [6216590417313596184, 12135535737515173162, 12223502257985377465, 4067016423041291712, 2033498728234454556, 10312693498001999503, 14379745362978120002, 14089094763285860515, 5900821135728867553, 8115665205857238136, 4064764624309788220, 2178661296164552476, 4058220421]) root9RL root9RR
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root9R_ok : root9R.inspect (nodeTestFields targets 8 root8 (fun tag ws => ExtraPrice.blended tag 8 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root9RL_ok root9RR_ok
def root9 : Cache := .node [15, 240, 3840, 4369, 8738, 17476, 34952, 61472] (limbs64 [2535972734584972568, 5030929884416461986, 14463464349888977514, 894230470433191138, 2178730674029494298, 9472811746669412739, 6754018506409370561, 6972559714474848756, 535585012195293424]) root9L root9R
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root9_ok : root9.inspect (nodeTestFields targets 8 root8 (fun tag ws => ExtraPrice.blended tag 8 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root9L_ok root9R_ok
theorem rootSafe9 : knownSafe targets 9 root9 := certifiedNodeFields targets (nonconstantList _ (by decide +kernel)) 8 _ _ rootSafe8 _ (fun t w => ExtraPrice.blended_ok t _ w) root9_ok
def root10L : Cache := (.node [15, 240, 512, 3840, 4369, 8738, 17476, 34952, 61440] (limbs64 [12232955415885535514, 268424246501935635, 7302113236486607914, 16186296662353290892, 8133997386832559224, 1447962134557558332, 726337733018455562, 9625384791065052933, 14379743163945361729, 16413243584540111331, 136171281496963297]) (.node [15, 64, 240, 3840, 4369, 8738, 17476, 34952, 61440] (limbs64 [12015757948258309658, 887676309972862250, 6436853480959883402, 16267356507843699349, 8133997386832559224, 4046537745093691964, 10812044232588693258, 10312746652246557315, 14379743163945361730, 16413243584540111331, 136171281496963297]) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 34952, 61440] (limbs64 [5530574485197120790, 1574365464565622933, 4892801053701597731, 1016754105760317838, 14376537005228147591, 11585372629168044960, 16267214622548588785, 8133994339570170992, 2916346719330311740, 2178749299507564316, 247694]) .leaf .leaf) .leaf) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 34952, 61440] (limbs64 [11106773965346728471, 3085377052351418820, 16341515299837006924, 2034634042670255683, 9633266058467182350, 14379461687760774086, 11800140329308229795, 16267356468206139632, 8714997200177740912, 4357498462649916456, 63409694]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root10L_ok : root10L.inspect (nodeTestFields targets 9 root9 (fun tag ws => ExtraPrice.blended tag 9 ws))=true := by decide +kernel
def root10R : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 34952, 61440] (limbs64 [6467223267743847960, 11676859751722272042, 12005024667093350568, 4066998831928987561, 2033498728232881692, 10163001652985185935, 4796085373247800198, 16413243618827456673, 17429994357405808881, 8714996914477218896, 1472925446572022840, 17021410145177374]) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 34952, 61440] (limbs64 [3081643613634729239, 4978115260978037588, 16341432639688972906, 2033499415964487249, 10240123393836041998, 4740889683376071495, 11621414723411566753, 17420916273941084240, 8717671212456492152, 4355158139264966204, 2033508212061703966, 1089370264860608447]) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 34952, 61440] (limbs64 [5893043886456268055, 4978115261055044746, 13302959517242792597, 2033499415964487249, 10240121710368229135, 5080937841910997831, 4884029680865304739, 17420916239312885849, 8715010119439367288, 1475194838563036732, 2178752529318775316, 1089370251975706430]) .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63624] (limbs64 [10110876129504260117, 261864681300989285, 1015765849769142805, 5120060855104431047, 16413243627489260003, 507269361]) .leaf .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root10R_ok : root10R.inspect (nodeTestFields targets 9 root9 (fun tag ws => ExtraPrice.blended tag 9 ws))=true := by decide +kernel
def root10 : Cache := .node [15, 240, 3840, 4369, 8738, 8946, 17476, 34952, 61440] (limbs64 [7333039463117661720, 5837739522677687573, 14457281964752349268, 4066998831928987618, 2033499346662002206, 9441246970105808527, 13947399816064648065, 16413102881276178912, 17429994399952828657, 5778650243132045392, 898734073374973480, 17021410187120412]) root10L root10R
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root10_ok : root10.inspect (nodeTestFields targets 9 root9 (fun tag ws => ExtraPrice.blended tag 9 ws))=true := ExtraPrice.inspectBranch _ _ _ _ _ (by decide +kernel) root10L_ok root10R_ok
theorem rootSafe10 : knownSafe targets 10 root10 := certifiedNodeFields targets (nonconstantList _ (by decide +kernel)) 9 _ _ rootSafe9 _ (fun t w => ExtraPrice.blended_ok t _ w) root10_ok
def root11 : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 61440] (limbs64 [10109508092226110232, 5882416623044088853, 13378112474321705334, 4066998831928978662, 2034633974525398556, 10312179304517322510, 14379452910200284103, 16413103989513052643, 1]) .leaf .leaf)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem root11_ok : root11.inspect (nodeTestFields targets 10 root10 (fun tag ws => ExtraPrice.blended tag 10 ws))=true := by decide +kernel
theorem rootSafe11 : knownSafe targets 11 root11 := certifiedNodeFields targets (nonconstantList _ (by decide +kernel)) 10 _ _ rootSafe10 _ (fun t w => ExtraPrice.blended_ok t _ w) root11_ok
theorem rootReject {C : Circuit} {j : Nat} (hm : Monotone2 C) (hs : C.size ≤ 11)
    (hf : PEqualNP.Represents.Represents A C) (hc : PEqualNP.Represents.Represents (fun u v => !(A u v)) {C with output:=j}) : False := by
  obtain ⟨S,sub,liveC⟩ := joint_live C j hm hf hc
  let ws := inputs.filter (fun w => decide (w∈S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : inputs.Nodup).filter _
  have alive : live basicOps targets.toFinset 11 ws.toFinset := by
    rw [he]; simpa [targets,goals] using lift_live_budget liveC hs
  have tag := candidate_live targets flags valid_flags (nonconstantList _ (by decide +kernel)) 11 root11 rootSafe11 hnd alive
  have yes : inputs.sublists.any (candidate targets flags 11 root11)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,tag⟩
  have no : inputs.sublists.any (candidate targets flags 11 root11)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end PEqualNP.Outside.L_clb_162

theorem PEqualNP.Outside.L_clb_162 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 11 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (855 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((855 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) := by
  rintro ⟨C, hm, hs, _, j, _, hf, hc⟩
  exact PEqualNP.Outside.L_clb_162.rootReject hm hs hf hc
