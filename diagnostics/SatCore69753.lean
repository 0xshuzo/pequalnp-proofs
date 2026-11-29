import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_69753.Lower
section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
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

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

end Live

abbrev Pt := Fin 5 × Fin 5
abbrev Wire := Set Pt
abbrev G := Wire × Wire × Bool

def init : Set Wire := {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨
    (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}
def step (A : Set Wire) (g : G) : Set Wire := A ∪
    {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
def target : Wire := {p | (26957187 : Nat).testBit (5*p.1.val+p.2.val) = true}
noncomputable def ops (a b : Wire) : Finset Wire := by
  classical
  exact {a ∩ b, a ∪ b}

theorem program {goal : Wire} (gs : List G) (A : Finset Wire)
    (h : goal ∈ gs.foldl step (A : Set Wire)) : build ops goal gs.length A := by
  classical
  induction gs generalizing A with
  | nil => exact h
  | cons g gs ih =>
    rcases g with ⟨a,b,op⟩
    let z : Wire := if op then a ∩ b else a ∪ b
    by_cases ready : a ∈ A ∧ b ∈ A
    · have eq : step (A : Set Wire) (a,b,op) = ((insert z A : Finset Wire) : Set Wire) := by
        ext w
        simp [step,z,ready.1,ready.2,or_comm]
      simp only [List.foldl_cons,eq] at h
      have tail := ih (insert z A) h
      by_cases old : z ∈ A
      · exact Or.inl (by simpa [Finset.insert_eq_of_mem old] using tail)
      · have ne : a ≠ b := by
          intro same
          subst b
          cases op <;> simp [z,ready.1] at old
        have mem : z ∈ ops a b := by cases op <;> simp [ops,z]
        exact Or.inr ⟨a,ready.1,b,ready.2,ne,z,mem,tail⟩
    · have eq : step (A : Set Wire) (a,b,op) = (A : Set Wire) := by
        ext w
        by_cases aa : a ∈ A
        · have hb : b ∉ A := fun hb => ready ⟨aa,hb⟩
          simp [step,hb]
        · simp [step,aa]
      exact Or.inl (ih A (by simpa only [List.foldl_cons,eq] using h))

theorem small_basis (gs : List G) (h : target ∈ gs.foldl step init) :
    ∃ s : Finset Wire, (∀ w ∈ s, w ∈ init) ∧ s.card ≤ gs.length + 1 ∧
      ∀ p ∈ target, ∀ q ∉ target, ∃ w ∈ s, p ∈ w ∧ q ∉ w := by
  classical
  let A := init.toFinset
  have hA : (↑A : Set Wire) = init := by simp [A]
  have hb := program gs A (by simpa only [hA] using h)
  obtain ⟨s,hs,run⟩ := compress hb
  refine ⟨s,fun w hw => by simpa [A] using hs hw,live_card run,?_⟩
  intro p hp q hq
  apply live_separates (fun w : Wire => p ∈ w ∧ q ∉ w) ⟨hp,hq⟩ _ run
  intro a b w hw h
  rcases (by simpa [ops] using hw : w = a ∩ b ∨ w = a ∪ b) with rfl | rfl
  · change (p ∈ a ∧ p ∈ b) ∧ ¬(q ∈ a ∧ q ∈ b) at h
    by_cases qa : q ∈ a
    · exact Or.inr ⟨h.1.2,fun qb => h.2 ⟨qa,qb⟩⟩
    · exact Or.inl ⟨h.1.1,qa⟩
  · change (p ∈ a ∨ p ∈ b) ∧ ¬(q ∈ a ∨ q ∈ b) at h
    exact h.1.elim (fun pa => Or.inl ⟨pa,fun qa => h.2 (Or.inl qa)⟩)
      (fun pb => Or.inr ⟨pb,fun qb => h.2 (Or.inr qb)⟩)

end PEqualNP.Outside.L_meta_69753.Lower
namespace PEqualNP.Outside.L_meta_69753.Lower
inductive Tree (α : Type)
  | atom (x : α)
  | pair (o : Bool) (a b : Tree α)

namespace Tree
variable {α : Type} [DecidableEq α]
def value (f : Bool → α → α → α) : Tree α → α
  | .atom x => x
  | .pair o a b => f o (value f a) (value f b)
def count (w : α) : Tree α → Nat
  | .atom x => if x = w then 1 else 0
  | .pair _ a b => count w a + count w b
def replace (z : α) (g : Tree α) : Tree α → Tree α
  | .atom x => if x = z then g else .atom x
  | .pair o a b => .pair o (replace z g a) (replace z g b)
theorem val_replace (f : Bool → α → α → α) (z : α) (g t : Tree α) (hg : value f g = z) :
    value f (replace z g t) = value f t := by
  induction t with
  | atom x => by_cases h : x = z <;> simp [replace,value,h,hg]
  | pair o a b ia ib => simp [replace,value,ia,ib]
theorem count_replace (z w : α) (g t : Tree α) : count w (replace z g t) =
    (if w = z then 0 else count w t) + count z t * count w g := by
  induction t with
  | atom x =>
    by_cases hx : x = z
    · subst x
      by_cases hw : w = z
      · subst w; simp [replace,count]
      · simp [replace,count,hw,Ne.symm hw]
    · by_cases hw : w = z
      · subst w; simp [replace,count,hx]
      · simp [replace,count,hx,hw]
  | pair o a b ia ib =>
    simp only [replace,count,ia,ib,Nat.add_mul]
    by_cases hw : w = z
    · simp only [if_pos hw,Nat.zero_add]
    · simp only [if_neg hw]; ac_rfl

theorem saturated (f : Bool → α → α → α) (target : α) (k : Nat) (s : Finset α)
    (h : live (fun a b => {f false a b,f true a b}) target k s)
    (size : s.card = k+1) : ∃ t : Tree α, value f t = target ∧
    ∀ w : α, count w t = (if w ∈ s then 1 else 0) := by
  induction k generalizing s with
  | zero =>
    change s = {target} at h
    subst s
    refine ⟨.atom target,rfl,?_⟩
    intro w
    by_cases e : target = w <;> simp_all [count,eq_comm]
  | succ k ih =>
    rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,hout,rest,rfl,tail⟩
    · have less := live_card skip
      omega
    · have zr : z ∉ rest := fun h => hout (by simp [h])
      have up := live_card tail
      rw [Finset.card_insert_of_notMem zr] at up
      have ins1 := Finset.card_insert_le b rest
      have ins2 := Finset.card_insert_le a (insert b rest)
      have na : a ∉ insert b rest := by
        intro p
        rw [Finset.insert_eq_of_mem p] at size
        omega
      have nb : b ∉ rest := by
        intro p
        rw [Finset.insert_eq_of_mem p] at size
        have li := Finset.card_insert_le a rest
        omega
      have ar : a ∉ rest := fun h => na (Finset.mem_insert_of_mem h)
      rw [Finset.card_insert_of_notMem na,Finset.card_insert_of_notMem nb] at size
      have ts : (insert z rest).card = k+1 := by rw [Finset.card_insert_of_notMem zr]; omega
      obtain ⟨t,eval,tick⟩ := ih _ tail ts
      obtain ⟨o,eq⟩ : ∃ o : Bool, f o a b = z := by
        rcases (by simpa using hz : z = f false a b ∨ z = f true a b) with e|e
        · exact ⟨false,e.symm⟩
        · exact ⟨true,e.symm⟩
      let g : Tree α := .pair o (.atom a) (.atom b)
      refine ⟨replace z g t,(val_replace f z g t eq).trans eval,?_⟩
      intro w
      rw [count_replace,tick,tick]
      have za : z ≠ a := fun e => hout (e ▸ ha)
      have zb : z ≠ b := fun e => hout (e ▸ hb)
      by_cases wa : w = a <;> by_cases wb : w = b <;> by_cases wz : w = z <;> by_cases wr : w ∈ rest <;>
        simp_all [g,count,eq_comm]
end Tree
end PEqualNP.Outside.L_meta_69753.Lower
namespace PEqualNP.Outside.L_meta_69753.Spectrum
def fixed : Array Nat := #[3, 12, 21, 26]
def table : Array (List Nat) := #[
[],
[2147483649],
[2147483649],
[2147483649],
[2147483649],
[2147483649],
[8],
[2147483656, 9],
[2147483657],
[2147483657],
[2147483657],
[2147483657],
[4096],
[2147487744, 4097],
[2147487745],
[2147487745],
[2147487745],
[2147487745],
[32768, 1],
[2147516416, 32769, 2147483649, 4097, 36864, 32776, 9],
[2147487753, 36873, 2147516417, 2147520512, 2147516424],
[2147520521],
[2147520521],
[2147520521],
[2097152],
[2149580800, 2097153],
[2149580801],
[2149580801],
[2149580801],
[2149580801],
[8388608, 2],
[2155872256, 8388609, 2147483650, 3, 2097154, 10485760, 8388616, 10],
[2149580810, 10485769, 2155872257, 2147483651, 2097155, 2157969408, 2155872264, 11],
[2157969417, 2149580811],
[2157969417, 2149580811],
[2157969417, 2149580811],
[536870912, 16],
[2684354560, 536870913, 536875008, 538968064, 4112, 2147483664, 17, 2097168],
[538972161, 2149584912, 2684354561, 2684358656, 2686451712, 4113, 2147483665, 2097169],
[2686455809, 2149584913],
[2686455809, 2149584913],
[2686455809, 2149584913],
[2147483648, 1, 2, 128, 8192, 32, 2097152, 16],
[2147483649, 2147483650, 3, 2147483776, 129, 2147491840, 8193, 2149580800, 2097153, 10, 2147483656, 2155872256, 9, 2147483664, 17, 536870914, 144, 4112, 12288, 536879104, 8388624, 8388736, 2684354560, 2147483680, 33, 32800, 4097, 2097184, 34, 2147516416, 136, 40960, 48, 2147487744, 32896, 8194, 538968064, 10485760],
[2097171, 2147483673, 8388633, 2155905032, 2684354569, 32810, 36912, 2684354570, 10485769, 51, 2149613569, 2155905152, 2155876353, 536875011, 37008, 10485904, 2147487747, 153, 2149613600, 538972161, 2684391424, 2155876368, 2684395520, 538976258, 40970, 2694840320, 12291, 2147491841, 11, 4113, 2147483681, 32801, 2097185, 2147483682, 2147483696, 2097200, 2147483777, 8388737, 2147483784, 32904, 32897, 8388744, 2147483792, 2097186, 536879105, 40961, 2147491842, 2147495936, 536883200, 45056],
[2694877193, 2149584923, 36923, 2158006416, 2686492682, 2155876377, 37017, 10485913, 2684358667, 2149613610, 2149617712, 538980355, 45067, 2149613601, 2147483699, 2155905153, 2147483801, 2155905160, 2097203, 2684395521, 2684399616, 2147495939],
[2149617723, 2158006425, 2686496779, 2694877193],
[2686496779, 2149617723, 2158006425, 2694877193],
[67108864],
[2214592512, 67108865],
[2214592513],
[2214592513],
[2214592513],
[2214592513],
[134217728, 4],
[2281701376, 134217729, 201326592, 2147483652, 5, 67108868, 134217736, 12],
[2214592524, 201326601, 2281701377, 2348810240, 2147483653, 67108869, 2281701384, 13],
[2348810249, 2214592525],
[2348810249, 2214592525],
[2348810249, 2214592525],
[1073741824, 256],
[3221225472, 1073741825, 4352, 2147483904, 257, 1073745920, 67109120, 1140850688],
[2214596864, 1140854785, 3221225473, 4353, 2147483905, 3221229568, 3288334336, 67109121],
[2214596865, 3288338433],
[2214596865, 3288338433],
[2214596865, 3288338433],
[2147483648, 2048, 1, 256, 4, 16384, 1024, 67108864],
[2147483649, 2147485696, 2049, 2147483904, 257, 2147483652, 5, 2147500032, 16385, 2214592512, 67108865, 12, 2147483656, 9, 2056, 4352, 2147487744, 1073741828, 1073758208, 16388, 20480, 2281701376, 3221225472, 2147484672, 33792, 4097, 67109888, 1140850688, 1025, 2147516416, 201326592, 1280, 134217984, 1028, 49152, 34816, 134219776, 2304],
[3221225484, 49164, 1140867076, 2281734152, 3221225481, 201326601, 3221274624, 2214625281, 2281736192, 33804, 3221262336, 2281705473, 1140854785, 1073745925, 2147487749, 20485, 2214626304, 2147483913, 67109125, 2313, 134217993, 1285, 201328896, 3422552064, 2281705728, 38144, 39168, 2147485697, 2147500033, 13, 2147500036, 2147484673, 33793, 67109889, 1073758209, 2147484676, 67109892, 34817, 134219777, 49153, 2147485704, 34824, 134219784, 2147504128, 1073762304, 53248, 4353, 2147484928, 67110144, 2147485952],
[3422588937, 3288383500, 2214596877, 38157, 2348849408, 2214626316, 3221229581, 53261, 1140871173, 201328905, 2214630656, 2281705737, 39177, 3221274625, 2281736193, 2214626305, 2281736200, 2147504133, 3221278720, 2147484933, 2147485961, 67110149],
[3288387597, 2214630669, 2348849417, 3422588937],
[3288387597, 2348849417, 2214630669, 3422588937],
[2147483648, 65536],
[2147483649, 2162688, 2147549184, 65537, 2149580800, 67174400, 2214592512],
[2216755200, 2216689665, 2147549185, 2162689, 67174401],
[2216755201],
[2216755201],
[2216755201],
[2147483648, 131072, 524288, 1, 8388608, 262144, 134217728, 8],
[2147483649, 2148007936, 2147614720, 131073, 524289, 2155872256, 8388609, 2147745792, 262145, 2281701376, 134217729, 2147483656, 9, 8912896, 3, 524296, 10, 12, 131074, 8388612, 262148, 5, 2097153, 2214592512, 67108865, 134348800, 201326592, 8650752, 67371008, 134742016, 134217730, 589824, 196608, 327680, 65537, 2149580800, 10485760, 2228224],
[67174405, 2290089992, 2147549193, 589833, 2149580810, 134348810, 2283798530, 2214592524, 8650764, 11075584, 201916416, 15, 2214592515, 201326595, 2222981124, 2149580805, 10485765, 2283929600, 2162691, 201523200, 2283798529, 2223243264, 196611, 2290614272, 10813440, 2222981121, 327685, 2148007937, 2147614721, 2147745793, 2147745796, 8912897, 2348810240, 134742017, 2148007944, 8912904, 134742024, 2148073472, 134348801, 2228225, 2147614722, 2228226, 2147680256, 2293760, 8650753, 67371009, 2147811328, 67436544, 2157969408, 67371012],
[2216755215, 2359296009, 201523211, 10813453, 2359885824, 2283929610, 2223243276, 2350907395, 2225078277, 2351104000, 11075593, 201916425, 2225405952, 2148073481, 2290614273, 2290614280, 2283929601, 2147680259, 2293763, 2223243265, 2147811333, 67436549],
[2225405965, 2359885833, 2351104011, 2216755215],
[2359885833, 2351104011, 2225405965, 2216755215],
[2147483648, 4096, 1048576, 268435456, 1, 536870912, 16777216, 1073741824],
[2147483649, 2147487744, 4097, 2148532224, 1048577, 2415919104, 268435457, 2684354560, 536870913, 2164260864, 16777217, 3221225472, 1073741825, 805306368, 268439552, 17, 4112, 257, 1048592, 1073741840, 1342177280, 2097153, 553648128, 83886080, 2214592512, 67108865, 1140850688, 536871168, 16777472, 4352, 1074790400, 268500992, 1114112, 16842752, 65537, 2149580800, 538968064, 3145728],
[2149584912, 2162705, 1114129, 4026531840, 807469056, 1409351680, 1141964800, 555810816, 3223322640, 2214592529, 1140850705, 3224371200, 3758100480, 2147553281, 268505089, 2751463425, 1074794512, 3223322625, 2768240640, 67174657, 2214596864, 2149581057, 2751463680, 538968321, 16843009, 4369, 553652480, 2148532225, 2415919105, 2164260865, 2148532240, 553648129, 83886081, 805306369, 2415984640, 2148597760, 2164326400, 3211264, 83951616, 3145744, 2686451712, 2415923200, 805310464, 1342181376, 1342177281, 1074790401, 3288334336, 3145729, 2164261120, 83886336],
[2216759569, 4095803392, 3827306497, 1141968913, 555815169, 3291545600, 2770403328, 3290431505, 3224375312, 807473153, 1409355777, 2753560833, 2768244992, 4026531841, 3224371201, 2148597777, 2768240641, 3211281, 2415988737, 4026535936, 2164326657, 83951873],
[3291549713, 4095807489, 2770407681, 2216759569],
[4095807489, 3291549713, 2770407681, 2216759569],
[2147483648, 8388608, 32768, 1, 2, 134217728, 4, 4096, 8, 536870912, 1073741824, 256, 2097152, 4194304, 33554432, 67108864, 16, 512, 64, 65536],
[2147483649, 2147516416, 2155872256, 8388609, 32769, 2147483650, 3, 2281701376, 134217729, 2147483652, 5, 2147483656, 9, 16777217, 2147483664, 17, 2147484160, 10, 513, 1073741828, 4112, 2147500032, 1073758208, 8388612, 514, 4194308, 67108868, 67108865, 268435457, 536870913, 2684354560, 3221225472, 1073741825, 2097153, 4194305, 2181038080, 32776, 8388616, 134217736, 524296, 1025, 2148007936, 134742016, 48, 1028, 49152, 8448, 536870914, 2097154, 33554434, 134217730, 12, 2147483712, 65, 2147485696, 134219776, 34816, 1073741888, 2147549184, 2162688, 67174400, 268500992, 589824, 1114112, 2050, 68, 16842752, 80, 8388624, 2097168, 1048592, 16400, 4194320, 134218240, 536871424, 2560, 1073741840, 2149580800, 65537, 538968064, 2056, 3145728, 8388736, 2147487744, 2147483776, 36864, 536875008, 1073745920, 4097, 32896, 136, 20480, 268439552, 537001984, 2228224, 33685504, 132, 33554433, 2151677952, 131073, 1077936128, 32800, 2097184, 2147483680, 33, 2147484672, 67109888, 524289, 34, 131074, 1048577, 570425344, 5242880, 192, 196608, 33792, 50331648, 2214592512, 1140850688, 83886080, 2147483904, 257, 4352, 536879104, 40960, 2147491840, 134217984, 1074003968, 536871168, 4456448, 33554688, 67109120, 67371008, 16777472, 8704, 768, 262145, 1280, 150994944, 8912896, 167772160, 9437184, 16448, 8388672, 327680, 201326592, 10485760, 262148, 12288, 2415919104, 805306368, 1342177280, 12582912],
[2148532233, 2415919113, 2684354570, 3221225484, 8912913, 8650769, 2228241, 134744072, 2155874312, 1073741845, 8388629, 3229614084, 4194325, 8913032, 2281701512, 37008, 9437328, 3221225616, 149, 153, 2162721, 2228258, 2147487753, 201326595, 2214592545, 2281701410, 3221225664, 49344, 805502976, 33825, 2214626304, 201523200, 50528256, 204, 2155876368, 2149584912, 1077940240, 2216689665, 2164260873, 2684354569, 150994953, 3221225481, 10485769, 201326601, 3229614096, 3145776, 3221225520, 2313, 537010178, 3229876224, 2281709570, 4369, 196611, 2818572290, 83887360, 2818572544, 2214592524, 12582924, 2214592515, 1285, 3229614144, 1342504960, 2149581057, 538968321, 2155872513, 10813440, 84213760, 1140850756, 2694840320, 1409351680, 2149582849, 2149582850, 15, 3221237760, 805318656, 16843009, 12291, 10485840, 805306371, 3229614081, 3221225475, 3233808384, 2216755200, 807469056, 85, 2281701393, 2214592529, 1140850705, 327685, 33685761, 39168, 134350850, 2290614272, 2149597185, 2570, 2818572800, 2147483669, 2155888644, 1074020356, 538968578, 2835349504, 2768240640, 2416508928, 151584768, 11075584, 201916416, 2149597200, 1074806800, 2684357120, 16405, 1342197760, 2684375040, 2214592641, 1342177285, 2684354565, 20485, 2214592644, 8650884, 2155876353, 2281705473, 538972161, 1140854785, 2818703360, 4456465, 2149580805, 268505089, 2283929600, 13056, 771, 201327360, 2281710080, 2147618817, 537006081, 589833, 2155888704, 553648131, 555810816, 2147749889, 1074008065, 10485765, 3230662656, 2147581953, 33804, 3224371200, 15728640, 20560, 2148040712, 67175425, 2149581825, 2155873284, 67372036, 2281736192, 1141964800, 3145731, 2415955968, 1074790405, 5242885, 33924, 83886085, 2148012033, 2149613600, 36873, 3342336, 32810, 9437193, 34850, 2684395520, 38144, 2684355840, 51, 134349057, 67371265, 134742273, 536871171, 134217987, 2147483907, 33554691, 2214600705, 40970, 2149580810, 5570560, 2684356864, 150997248, 2307, 3422552064, 36912, 2281705728, 2214596864, 2818572289, 570429696, 167772170, 1145307136, 1114129, 3221274624, 2214600960, 553656576, 8451, 251658240, 2223243264, 42240, 49164, 10027008, 2155905152, 572653568, 34952, 49200, 2852126720, 43520, 61440, 50331651, 4026531840, 2151677956, 12582913, 2181038082, 2147483713, 134219777, 2147483716, 2164326400, 2147483728, 1077936132, 8388737, 2147614722, 33685506, 193, 8388800, 2147680256, 208, 536879105, 2151940096, 2151677953, 1077936129, 50331904, 167772416, 2147811328, 1073741889, 8388673, 8388676, 2147745796, 4456452, 1073741904, 2151677968, 12582928, 2147484161, 2147484162, 1073758209, 134218241, 536871425, 134218242, 134220288, 2561, 2147484416, 536871680, 2816, 536879616, 8705, 8706, 1073758272, 16449, 16452, 2152726528, 34817, 2148597760, 2181038081, 570425345, 167772161, 1078984704, 40961, 2181038336, 2164261120, 570425346, 2148532240, 5242896, 49153, 2197815296, 587202560, 32897, 2181169152, 167903232, 12845056],
[2751463695, 2283802899, 39219, 2694841605, 11075737, 4026531855, 2768240655, 2779054080, 3342387, 2835388672, 3424649235, 2846425088, 3422552115, 1141981205, 3430940697, 2694860805, 2223277188, 3959427075, 10813589, 2223277068, 3758100495, 3223322655, 3768586245, 805515267, 4228055040, 2216789025, 2416545801, 3425894400, 39321, 2283962410, 2283964450, 2761949445, 2818744330, 2829058313, 10027161, 1409372165, 201525507, 3224408112, 201918729, 2694842633, 151587081, 3224371215, 2768278784, 2283933969, 2223247633, 2290618641, 2222985493, 2290094361, 555819267, 2768282880, 3229925388, 3432579072, 1342525445, 42255, 2290649224, 3224420400, 3422552217, 807481347, 49215, 3230699664, 38293, 4026593280, 84215045, 4037345280, 61455, 3422564355, 1141968913, 2214596877, 4095803392, 2348849408, 201523211, 2963865600, 3691577344, 2359885824, 251658251, 3288334540, 33839, 2157989968, 2686454282, 2149584923, 38193, 2686492682, 1145311249, 15728653, 3827306497, 572657921, 36923, 2359296009, 38157, 10813453, 3288383500, 555815169, 2348823296, 2158006416, 2214592541, 221, 1074794517, 2885681161, 3231711241, 2835349513, 2149584917, 3233808396, 50528513, 3296723012, 1140850773, 10485845, 3221274816, 2155921600, 251854848, 589496320, 49356, 2149597205, 3296739332, 53456, 2820673537, 3231711376, 12582941, 2214592661, 2818707457, 13059, 50528259, 3229880321, 2852131072, 8650781, 3233812496, 1077940245, 47872, 3230662665, 2820669954, 20565, 2149581067, 134349067, 2820677634, 167772427, 16056320, 1146421248, 2885683456, 2149583107, 553652483, 2214596867, 570429699, 5570565, 3236954112, 2214600963, 2936012800, 3296727041, 3301179392, 2854354944, 5570577, 2885681920, 201327363, 538968835, 2281744896, 2684398080, 43530, 2827, 2852126730, 3231711312, 3233808385, 2147811333, 2151677973, 3229614145, 2155888705, 2147483733, 134350858, 2148532249, 2155905153, 572653570, 3221225665, 49345, 2198011904, 2164326657, 2147680259, 2164326409, 1145307140, 50331907, 34858, 1078988816, 167903489, 33685763, 2818572801, 2281710081, 2684357121, 3223339009, 12845068, 218693632, 2151940113, 12845073, 8650892, 1074810896, 11534480, 2147484419, 2818580992, 4456469, 2281710082, 538976770, 3229630528, 2147618819, 1140867140, 2155888708, 2147684353, 1141129220, 167903242, 2818574848, 587206912, 3229614272, 2147815425, 251658496, 1073762384, 3221225680, 10485968, 2147749893, 2281736193, 2149615617, 2152726533, 33932, 134220298, 2852126721, 2222981249, 2684395521, 2181169409, 2181038339, 2148597769, 2751471617, 2164261129, 2153054208, 218106112, 8388812, 15728656, 539107330, 2148597777, 3221274625, 5242901, 12124160, 2149629953, 1409613824, 2214633473, 2214625409, 553660672, 46336, 2283800577, 1078984709, 536883968, 43521, 201329408, 2684357376, 53296, 2197815299, 587202563, 807600128, 2181169154, 8388801, 2151940100, 134220289, 536879617, 1073758273, 2197815552, 2152726544],
[3425931323, 2779092237, 2359925145, 4095864847, 2770445583, 4228100107, 3291594815, 3432616089, 2225444245, 2846464265, 2351143219, 4037398541, 2216789039, 2216759583, 3969945609, 2216793393, 2963902473, 3691614217, 3433037977, 2896169225, 3224375327, 2768245007, 2283933979, 2223247645, 3961532419, 4238934016, 3835711493, 38207, 4230152192, 3288334557, 2936012811, 3298820181, 2938306560, 2223277196, 3304390656, 3233812509, 2854359297, 3297034252, 2283964458, 16056333, 218695945, 201525515, 807612419, 12124313, 2686454539, 10813597, 589500673, 2768286976, 2887779075, 3224424496, 53311, 2157989973, 3232796816, 3301183505, 53469, 4104454144, 3288383692, 2913533952, 2348823299, 46351, 2820841482, 38301, 2852131083, 3434676224, 2686495242, 251854859, 1146425361, 2902497536, 39227, 2158022864, 1409634309, 1141985301, 2348858112, 47883, 3236954125, 555823363, 10485981, 251658507, 572657923, 16056337, 201329419, 2854354954, 1140871253, 1145311253, 3301179404, 2155921612, 3236958224, 2820672010, 2885694208, 538981123, 3296723148, 3231731792, 2936017152, 2281744906, 589496323, 3221278928, 2684402432, 251855105, 1146421253, 15728669, 2153054225, 3221274817, 2155921601, 2198012161, 3296739396, 3231711440, 2153054213, 5570581, 3229663424, 2281744897, 2684398081, 2885683968, 2820678146, 1078988821, 12845085, 167903499, 587206915, 2818615808, 2198011907, 50528515, 2151940117, 2152726549, 3229614273, 3229630529, 2197815555, 2818574849, 2818580993, 2181169411],
[4230197259, 4095864847, 3425931323, 3291598911, 3434713241, 2779092237, 2770449679, 2225444253, 2913573129, 2351143227, 2359925145, 4104507405, 2216793407, 4238970889, 3304390669, 2938310913, 3288387805, 2158022877, 2938306571, 3304394769, 2348858123, 2686499595, 3298820317, 2854359307, 3301183517, 3298840661, 3236958237, 2887791363, 2936017163, 2887781131, 16056349, 589500675, 3296772300, 2820712970, 1146425365, 3231764688, 2885729024, 251855115, 2153054229, 3229663425, 2818615809, 2198012163]]

def entry (u k : Nat) : List Nat := table[u*6+k]!
def vals (f : Nat) : List Nat := (List.range 32).filter (fun x => f.testBit x)
def merge (o : Bool) (x y : Nat) := if o then x &&& y else x ||| y
def image (o : Bool) (a b : Nat) : List Nat :=
  (vals a).flatMap (fun x => (vals b).map (merge o x))
def check (l c r d : Nat) : Bool :=
  (entry l c).all fun a => (entry r d).all fun b => [true,false].all fun o =>
    let outs := image o a b
    (entry (l ||| r) (c+d)).any (fun w => outs.all (fun t => w.testBit t))

theorem glue {l c r d a b : Nat} (checked : check l c r d = true)
    (ha : a ∈ entry l c) (hb : b ∈ entry r d) (o : Bool) :
    ∃ w ∈ entry (l ||| r) (c+d), ∀ x ∈ vals a, ∀ y ∈ vals b, w.testBit (merge o x y) = true := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked a ha) b hb) o
    (by cases o <;> simp)
  obtain ⟨w,hw,h⟩ := List.any_eq_true.mp H
  refine ⟨w,hw,?_⟩
  intro x hx y hy
  exact List.all_eq_true.mp h _ (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩)

inductive Form : Nat → Nat → (Fin 5 → Nat) → Prop
  | row (i : Fin 4) : Form (2^i.val) 0 (fun _ => fixed[i.val]!)
  | col (b : Fin 5 → Bool) : Form 0 1 (fun j => if b j then 31 else 0)
  | node {l c r d x y} (o : Bool) (disj : l &&& r = 0) (a : Form l c x) (b : Form r d y) :
      Form (l ||| r) (c+d) (fun j => merge o (x j) (y j))
class ClosedPrices : Prop where
  mergeValid {l c r d : Nat} (hl : l < 16) (hr : r < 16) (hk : c+d ≤ 5) (h : l &&& r = 0) :
    check l c r d = true
theorem leafRow : ∀ i : Fin 4, ∃ m ∈ entry (2^i.val) 0, fixed[i.val]! ∈ vals m := by
  intro i
  refine ⟨2^(fixed[i.val]!),?_⟩
  fin_cases i <;> decide +kernel
theorem leafCol : ∃ m ∈ entry 0 1, 0 ∈ vals m ∧ 31 ∈ vals m := by
  exact ⟨2147483649,by decide +kernel⟩

theorem contained [ClosedPrices] {u k f} (t : Form u k f) (bound : k ≤ 5) :
    u < 16 ∧ ∃ m ∈ entry u k, ∀ j, f j ∈ vals m := by
  induction t with
  | row i =>
    obtain ⟨m,hm,h⟩ := leafRow i
    exact ⟨(by fin_cases i <;> decide),m,hm,fun _ => h⟩
  | col b =>
    obtain ⟨m,hm,h0,h1⟩ := leafCol
    exact ⟨by decide,m,hm,fun j => by cases b j <;> simp_all⟩
  | @node l c r d x y o disj a b ia ib =>
    obtain ⟨hl,m,hm,hx⟩ := ia (by omega)
    obtain ⟨hr,n,hn,hy⟩ := ib (by omega)
    obtain ⟨w,hw,C⟩ := glue (ClosedPrices.mergeValid hl hr bound disj) hm hn o
    have small : ∀ s t : Fin 16, (s.val ||| t.val) < 16 := by decide
    have valSmall : ∀ op : Bool, ∀ v w : Fin 32, merge op v.val w.val < 32 := by decide +kernel
    refine ⟨small ⟨l,hl⟩ ⟨r,hr⟩,w,hw,?_⟩
    intro j
    have X := hx j
    have Y := hy j
    have hxc : x j < 32 := List.mem_range.mp (List.mem_filter.mp X).1
    have hyc : y j < 32 := List.mem_range.mp (List.mem_filter.mp Y).1
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (valSmall o ⟨_,hxc⟩ ⟨_,hyc⟩),C _ X _ Y⟩
def bad : List (List Nat) := [
[3, 12, 21, 22, 25],
[3, 12, 21, 22, 26],
[3, 12, 21, 25, 26],
[3, 12, 22, 25, 26],
[3, 13, 14, 20, 25],
[3, 13, 14, 20, 26],
[3, 13, 14, 21, 24],
[3, 13, 14, 22, 24],
[3, 13, 20, 25, 26],
[3, 13, 21, 22, 24],
[3, 14, 20, 25, 26],
[3, 14, 21, 22, 24],
[5, 10, 19, 22, 25],
[5, 10, 19, 22, 28],
[5, 10, 19, 25, 28],
[5, 10, 22, 25, 28],
[5, 11, 14, 18, 25],
[5, 11, 14, 18, 28],
[5, 11, 14, 19, 24],
[5, 11, 14, 22, 24],
[5, 11, 18, 25, 28],
[5, 11, 19, 22, 24],
[5, 14, 18, 25, 28],
[5, 14, 19, 22, 24],
[6, 9, 19, 21, 26],
[6, 9, 19, 21, 28],
[6, 9, 19, 26, 28],
[6, 9, 21, 26, 28],
[6, 11, 13, 17, 26],
[6, 11, 13, 17, 28],
[6, 11, 13, 19, 24],
[6, 11, 13, 21, 24],
[6, 11, 17, 26, 28],
[6, 11, 19, 21, 24],
[6, 13, 17, 26, 28],
[6, 13, 19, 21, 24],
[7, 9, 14, 18, 21],
[7, 9, 14, 18, 28],
[7, 9, 14, 19, 20],
[7, 9, 14, 20, 26],
[7, 9, 18, 21, 28],
[7, 9, 19, 20, 26],
[7, 10, 13, 17, 22],
[7, 10, 13, 17, 28],
[7, 10, 13, 19, 20],
[7, 10, 13, 20, 25],
[7, 10, 17, 22, 28],
[7, 10, 19, 20, 25],
[7, 11, 12, 17, 22],
[7, 11, 12, 17, 26],
[7, 11, 12, 18, 21],
[7, 11, 12, 18, 25],
[7, 12, 17, 22, 26],
[7, 12, 18, 21, 25],
[9, 14, 18, 21, 28],
[9, 14, 19, 20, 26],
[10, 13, 17, 22, 28],
[10, 13, 19, 20, 25],
[11, 12, 17, 22, 26],
[11, 12, 18, 21, 25]]

class TerminalPrices : Prop where
  terminal : (entry 15 5).all (fun m => bad.all (fun t => !(t.all (fun v => m.testBit v)))) = true
theorem impossible [ClosedPrices] [TerminalPrices] {f : Fin 5 → Nat} {g : List Nat} (hg : g ∈ bad) (rows : ∀ v ∈ g, ∃ j, f j = v)
    (tree : Form 15 5 f) : False := by
  obtain ⟨_,m,hm,each⟩ := contained tree (by decide)
  have veto := List.all_eq_true.mp (List.all_eq_true.mp TerminalPrices.terminal m hm) g hg
  have all : g.all (fun v => m.testBit v) = true := by
    apply List.all_eq_true.mpr
    intro v hv
    obtain ⟨j,rfl⟩ := rows v hv
    exact (List.mem_filter.mp (each j)).2
  simp [all] at veto
end PEqualNP.Outside.L_meta_69753.Spectrum
namespace PEqualNP.Outside.L_meta_69753.Lower.Tree
open PEqualNP.Outside.L_meta_69753.Spectrum
variable {α : Type} [DecidableEq α]

def rowSet (label : α → Option (Fin 4)) : Tree α → Finset (Fin 4)
  | .atom x => (label x).toFinset
  | .pair _ a b => rowSet label a ∪ rowSet label b
def rowUse (label : α → Option (Fin 4)) (i : Fin 4) : Tree α → Nat
  | .atom x => if label x = some i then 1 else 0
  | .pair _ a b => rowUse label i a + rowUse label i b
def colsUsed (label : α → Option (Fin 4)) : Tree α → Nat
  | .atom x => if (label x).isSome then 0 else 1
  | .pair _ a b => colsUsed label a + colsUsed label b
def readTree (input : α → Fin 5 → Nat) : Tree α → Fin 5 → Nat
  | .atom x => input x
  | .pair o a b => fun j => merge o (readTree input a j) (readTree input b j)
def code (s : Finset (Fin 4)) : Nat := s.sum (fun i => 2^i.val)
theorem code_union : ∀ a b : Finset (Fin 4), code (a ∪ b) = code a ||| code b := by decide +kernel
theorem code_disjoint : ∀ a b : Finset (Fin 4), Disjoint a b → code a &&& code b = 0 := by decide +kernel

theorem rowSet_use (label : α → Option (Fin 4)) (i : Fin 4) (t : Tree α) :
    i ∈ rowSet label t ↔ 0 < rowUse label i t := by
  induction t with
  | atom x => cases h : label x with
    | none => simp [rowSet,rowUse,h]
    | some y => by_cases e : y = i <;> simp_all [rowSet,rowUse,eq_comm]
  | pair o a b ia ib =>
    simp only [rowSet,Finset.mem_union,ia,ib,rowUse]
    omega

theorem translate (label : α → Option (Fin 4)) (input : α → Fin 5 → Nat) (t : Tree α)
    (linear : ∀ i, rowUse label i t ≤ 1)
    (atom : ∀ x, 0 < count x t →
      Form (code ((label x).toFinset)) (if (label x).isSome then 0 else 1) (input x)) :
    Form (code (rowSet label t)) (colsUsed label t) (readTree input t) := by
  induction t with
  | atom w => exact atom w (by simp [count])
  | pair o a b ia ib =>
    have left (i) : rowUse label i a ≤ 1 := by have h := linear i; change _ + _ ≤ 1 at h; omega
    have right (i) : rowUse label i b ≤ 1 := by have h := linear i; change _ + _ ≤ 1 at h; omega
    have dl : Disjoint (rowSet label a) (rowSet label b) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have aPos := (rowSet_use label i a).mp hi
      have bPos := (rowSet_use label i b).mp hj
      have bound := linear i
      change _ + _ ≤ 1 at bound
      omega
    have la := ia left (fun x hx => atom x (by change 0 < _ + _; omega))
    have lb := ib right (fun x hx => atom x (by change 0 < _ + _; omega))
    simpa only [rowSet,code_union,colsUsed,readTree] using Form.node o (code_disjoint _ _ dl) la lb

theorem use_of_unique (label : α → Option (Fin 4)) (keys : Fin 4 → α)
    (codeEq : ∀ x i, label x = some i ↔ x = keys i) (t : Tree α) (i : Fin 4) :
    rowUse label i t = count (keys i) t := by
  induction t with
  | atom x => simp [rowUse,count,codeEq]
  | pair o a b ia ib => simp [rowUse,count,ia,ib]

end PEqualNP.Outside.L_meta_69753.Lower.Tree
namespace PEqualNP.Outside.L_meta_69753.Lower.Tree
open PEqualNP.Outside.L_meta_69753.Spectrum
variable {α : Type} [DecidableEq α]

theorem col_sum (label : α → Option (Fin 4)) (t : Tree α) (C : Finset α)
    (part : ∀ x, 0 < count x t → (label x = none ↔ x ∈ C)) :
    colsUsed label t = C.sum (fun w => count w t) := by
  induction t with
  | atom x =>
    have rule := part x (by simp [count])
    cases h : label x with
    | none =>
      have hc := rule.mp h
      simp [colsUsed,h,count,eq_comm,hc]
    | some i =>
      have hc : x ∉ C := fun e => by have := rule.mpr e; simp_all
      simp [colsUsed,h,count,eq_comm,hc]
  | pair o a b ia ib =>
    rw [colsUsed,ia (fun x hx => part x (by change 0 < _ + _; omega)),
        ib (fun x hx => part x (by change 0 < _ + _; omega))]
    simp [count,Finset.sum_add_distrib]

theorem eval_read (f : Bool → α → α → α) (obs : α → Fin 5 → Nat)
    (hom : ∀ o a b j, obs (f o a b) j = merge o (obs a j) (obs b j)) (t : Tree α) (j : Fin 5) :
    readTree obs t j = obs (value f t) j := by
  induction t with
  | atom x => rfl
  | pair o a b ia ib => simp [readTree,value,hom,ia,ib]

theorem branch [ClosedPrices] [TerminalPrices] (f : Bool → α → α → α) (target : α) (s C : Finset α)
    (run : live (fun a b => {f false a b,f true a b}) target 8 s) (mass : s.card = 9)
    (label : α → Option (Fin 4)) (keys : Fin 4 → α)
    (keyEq : ∀ x i, label x = some i ↔ x = keys i) (keyMem : ∀ i, keys i ∈ s)
    (part : ∀ w ∈ s, label w = none ↔ w ∈ C) (Csub : C ⊆ s) (Ccard : C.card = 5)
    (obs : α → Fin 5 → Nat) (hom : ∀ o a b j, obs (f o a b) j = merge o (obs a j) (obs b j))
    (atomForm : ∀ w ∈ s, Form (code ((label w).toFinset)) (if (label w).isSome then 0 else 1) (obs w))
    (badRows : ∃ g ∈ bad, ∀ v ∈ g, ∃ j, obs target j = v) : False := by
  obtain ⟨t,ht,ticks⟩ := saturated f target 8 s run mass
  have present (w) (occ : 0 < count w t) : w ∈ s := by
    by_contra no
    simp [ticks,no] at occ
  have rows (i : Fin 4) : rowUse label i t = 1 := by
    rw [use_of_unique label keys keyEq t i,ticks]
    simp [keyMem]
  have full : rowSet label t = Finset.univ := by
    ext i
    simp [rowSet_use,rows]
  have cCount : colsUsed label t = 5 := by
    rw [col_sum label t C (fun w hw => part w (present w hw))]
    calc
      C.sum (fun w => count w t) = C.sum (fun _ => 1) := by
        apply Finset.sum_congr rfl
        intro w hw
        simp [ticks,Csub hw]
      _ = 5 := by simpa using Ccard
  obtain ⟨g,hg,all⟩ := badRows
  have family := translate label obs t (fun i => Nat.le_of_eq (rows i)) (fun w h => atomForm w (present w h))
  rw [full,cCount,show code Finset.univ = 15 by decide] at family
  apply impossible hg _ family
  intro v hv
  obtain ⟨j,hit⟩ := all v hv
  exact ⟨j,by rw [eval_read f obs hom t j,ht,hit]⟩
end PEqualNP.Outside.L_meta_69753.Lower.Tree
