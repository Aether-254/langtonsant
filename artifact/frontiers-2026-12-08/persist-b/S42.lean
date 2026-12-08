import DiagonalRankZeroLane

/-!
# S42 — Lane counting at the extreme layers of a consistent anti-diagonal word

Round 122 (research track B).  For `ConsistentWord P w` with full drift
`wordDrift P w = diagDrift m` (`m > 0`), the whole target of the campaign

    `period_ge_10c_uncond`  reduces to  `c <= b`

where `c` resp. `b` is the number of phases on the top resp. bottom layer.
This file turns `BotOccupied` (`every lane is occupied on the bottom layer`)
into a *pure counting* statement, without any of the lost `S30/S40/S41`
machinery:

* `botPhase_lane_inj` / `topPhase_lane_inj`: two phases of the same extreme
  layer whose `x`-coordinates agree modulo `m` are equal.  This uses only the
  repo rigidity theorems
  `TwoCellDiagonal.{bot,top}Layer_class_length_le_one_of_layer_zero`.
* `botPhases_length_le_m`, `topPhases_length_le_m`: both extreme layers carry
  at most `m` phases (pigeonhole into `List.range m` via `x % m`).
* `botOccupied_imp_botPhases_eq_m`: `BotOccupied m P w -> b = m`.
* `c_le_b_of_botOccupied`: `BotOccupied m P w -> c <= b`.

Everything is checked by the Lean kernel only (no `sorry`, no `axiom`, no
`native_decide`); each headline theorem is axiom-audited at the end of the
file.

Sanity note (Round 122 probe, `s122_probe3.py`): the *geometric* constraints
alone (exact step rules, drift `(m,-m)`, closed walk, direction closure,
`topLayer` odd) admit `b < m` — so no argument of this file may be expected to
prove `BotOccupied`; the counting reduction is the honest content.
-/

namespace LangtonsAnt
namespace S42

open DiagonalMultipleLanes

/-! ## 0. The phase list of one layer -/

/-- Phases `i < P` whose cell lies on layer `t`. -/
def layerPhases (P : Nat) (w : Nat → Bool) (t : Int) : List Nat :=
  (List.range P).filter (fun i => decide (layer (wordPos w i) = t))

/-- Every translation class of the bottom layer is nonempty, i.e. every lane
(mod `m`) is visited on the bottom layer. -/
def BotOccupied (m P : Nat) (w : Nat → Bool) : Prop :=
  ∀ r : Int,
    (Drift.classPhases (diagDrift m) P w (laneCell (botLayer P w) r)).length ≠ 0

theorem layerPhases_nodup (P : Nat) (w : Nat → Bool) (t : Int) :
    (layerPhases P w t).Nodup :=
  List.nodup_range.filter _

theorem mem_layerPhases {P i : Nat} {w : Nat → Bool} {t : Int} :
    i ∈ layerPhases P w t ↔ i < P ∧ layer (wordPos w i) = t := by
  simp [layerPhases]

theorem layerPhases_length_pos {P : Nat} {w : Nat → Bool} {t : Int}
    (h : ∃ i, i < P ∧ layer (wordPos w i) = t) :
    0 < (layerPhases P w t).length := by
  obtain ⟨i, hi, hit⟩ := h
  exact List.length_pos_of_mem (mem_layerPhases.mpr ⟨hi, hit⟩)

/-! ## 1. Injectivity of extreme-layer phases in the lane coordinate -/

/-- A list remains `Nodup` after mapping an injective-on-the-list function. -/
theorem nodup_map_of_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → l.Nodup →
      (l.map f).Nodup
  | [], _, _ => by simp
  | a :: t, hinj, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj ?_ hnd.2⟩
    · intro hmem
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
      have hab : a = b :=
        hinj a (by simp) b (by simp [hb]) hfb.symm
      exact hnd.1 (hab ▸ hb)
    · intro x hx y hy heq
      exact hinj x (by simp [hx]) y (by simp [hy]) heq

theorem botPhase_lane_inj {m P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    {i j : Nat} (hi : i < P) (hj : j < P)
    (hib : layer (wordPos w i) = botLayer P w)
    (hjb : layer (wordPos w j) = botLayer P w)
    (hmod : (wordPos w i).1 % (m : Int) = (wordPos w j).1 % (m : Int)) : i = j := by
  have hlv : layer (wordDrift P w) = 0 := by
    rw [hd]; exact layer_diagDrift m
  have huniq :=
    (TwoCellDiagonal.botLayer_phase_rigid_of_layer_zero h hlv hi hib).2.2.2.2.2.2.1
  have hsc : Drift.SameClass (diagDrift m) (wordPos w j) (wordPos w i) :=
    (sameClass_diagDrift_iff hm (wordPos w j) (wordPos w i)).mpr
      ⟨by rw [hjb, hib], hmod.symm⟩
  have hsc' : Drift.SameClass (wordDrift P w) (wordPos w j) (wordPos w i) := by
    rw [hd]; exact hsc
  exact (huniq j hj hsc').symm

theorem topPhase_lane_inj {m P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    {i j : Nat} (hi : i < P) (hj : j < P)
    (hit : layer (wordPos w i) = topLayer P w)
    (hjt : layer (wordPos w j) = topLayer P w)
    (hmod : (wordPos w i).1 % (m : Int) = (wordPos w j).1 % (m : Int)) : i = j := by
  have hlv : layer (wordDrift P w) = 0 := by
    rw [hd]; exact layer_diagDrift m
  have huniq :=
    (TwoCellDiagonal.topLayer_phase_rigid_of_layer_zero h hlv hi hit).2.2.2.2.2.2.1
  have hsc : Drift.SameClass (diagDrift m) (wordPos w j) (wordPos w i) :=
    (sameClass_diagDrift_iff hm (wordPos w j) (wordPos w i)).mpr
      ⟨by rw [hjt, hit], hmod.symm⟩
  have hsc' : Drift.SameClass (wordDrift P w) (wordPos w j) (wordPos w i) := by
    rw [hd]; exact hsc
  exact (huniq j hj hsc').symm

/-! ## 2. `x % m` as a `Nodup` certificate: at most `m` phases per extreme layer -/

/-- The `x`-residues of the phases of a list, as `Nat`s. -/
def laneResidue (m : Nat) (w : Nat → Bool) (i : Nat) : Nat :=
  ((wordPos w i).1 % (m : Int)).toNat

theorem laneResidue_eq_iff {m : Nat} (hm : 0 < m) {w : Nat → Bool} {i j : Nat} :
    laneResidue m w i = laneResidue m w j ↔
      (wordPos w i).1 % (m : Int) = (wordPos w j).1 % (m : Int) := by
  have hmne : (m : Int) ≠ 0 := by omega
  have hi : 0 ≤ (wordPos w i).1 % (m : Int) := Int.emod_nonneg _ hmne
  have hj : 0 ≤ (wordPos w j).1 % (m : Int) := Int.emod_nonneg _ hmne
  constructor
  · intro heq
    calc (wordPos w i).1 % (m : Int)
        = ((laneResidue m w i : Nat) : Int) := (Int.toNat_of_nonneg hi).symm
      _ = ((laneResidue m w j : Nat) : Int) := by rw [heq]
      _ = (wordPos w j).1 % (m : Int) := Int.toNat_of_nonneg hj
  · intro heq
    unfold laneResidue
    rw [heq]

theorem laneResidue_lt {m : Nat} (hm : 0 < m) {w : Nat → Bool} (i : Nat) :
    laneResidue m w i < m := by
  have hmne : (m : Int) ≠ 0 := by omega
  have hpos : 0 ≤ (wordPos w i).1 % (m : Int) := Int.emod_nonneg _ hmne
  have hlt : (wordPos w i).1 % (m : Int) < (m : Int) := Int.emod_lt_of_pos _ (by omega)
  have hcast : ((laneResidue m w i : Nat) : Int) = (wordPos w i).1 % (m : Int) :=
    Int.toNat_of_nonneg hpos
  unfold laneResidue
  omega

theorem botPhases_length_le_m {m P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hm : 0 < m) (hd : wordDrift P w = diagDrift m) :
    (layerPhases P w (botLayer P w)).length ≤ m := by
  have hinj : ∀ a ∈ layerPhases P w (botLayer P w),
      ∀ b ∈ layerPhases P w (botLayer P w),
        laneResidue m w a = laneResidue m w b → a = b := by
    intro a ha b hb heq
    obtain ⟨haP, hab⟩ := mem_layerPhases.mp ha
    obtain ⟨hbP, hbb⟩ := mem_layerPhases.mp hb
    exact botPhase_lane_inj h hm hd haP hbP hab hbb (laneResidue_eq_iff hm |>.mp heq)
  have hnd := nodup_map_of_inj hinj (layerPhases_nodup P w (botLayer P w))
  have hsub : ∀ x ∈ (layerPhases P w (botLayer P w)).map (laneResidue m w),
      x ∈ List.range m := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (laneResidue_lt hm i)
  have hle := hnd.length_le_of_subset hsub
  rwa [List.length_map, List.length_range] at hle

theorem topPhases_length_le_m {m P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hm : 0 < m) (hd : wordDrift P w = diagDrift m) :
    (layerPhases P w (topLayer P w)).length ≤ m := by
  have hinj : ∀ a ∈ layerPhases P w (topLayer P w),
      ∀ b ∈ layerPhases P w (topLayer P w),
        laneResidue m w a = laneResidue m w b → a = b := by
    intro a ha b hb heq
    obtain ⟨haP, hat⟩ := mem_layerPhases.mp ha
    obtain ⟨hbP, hbt⟩ := mem_layerPhases.mp hb
    exact topPhase_lane_inj h hm hd haP hbP hat hbt (laneResidue_eq_iff hm |>.mp heq)
  have hnd := nodup_map_of_inj hinj (layerPhases_nodup P w (topLayer P w))
  have hsub : ∀ x ∈ (layerPhases P w (topLayer P w)).map (laneResidue m w),
      x ∈ List.range m := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (laneResidue_lt hm i)
  have hle := hnd.length_le_of_subset hsub
  rwa [List.length_map, List.length_range] at hle

/-- Every translation class meeting the bottom layer consists of exactly one
phase (repo rigidity + drift rewrite).  This is what makes `BotOccupied` a
counting statement: the bottom layer carries exactly one phase per occupied
lane, so `BotOccupied <-> b = m`. -/
theorem botClass_length_eq_one {m P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (_hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    {i : Nat} (hi : i < P) (hib : layer (wordPos w i) = botLayer P w) :
    (Drift.classPhases (diagDrift m) P w (wordPos w i)).length = 1 := by
  have hlv : layer (wordDrift P w) = 0 := by
    rw [hd]; exact layer_diagDrift m
  have h1 := (TwoCellDiagonal.botLayer_phase_rigid_of_layer_zero h hlv hi hib).2.2.2.2.2.1
  have hs : sameClassPhases P w i = Drift.classPhases (diagDrift m) P w (wordPos w i) := by
    unfold sameClassPhases
    rw [hd]
  rwa [hs] at h1

/-- Top-layer analogue: every translation class meeting the top layer is a
singleton. -/
theorem topClass_length_eq_one {m P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (_hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    {i : Nat} (hi : i < P) (hit : layer (wordPos w i) = topLayer P w) :
    (Drift.classPhases (diagDrift m) P w (wordPos w i)).length = 1 := by
  have hlv : layer (wordDrift P w) = 0 := by
    rw [hd]; exact layer_diagDrift m
  have h1 := (TwoCellDiagonal.topLayer_phase_rigid_of_layer_zero h hlv hi hit).2.2.2.2.2.1
  have hs : sameClassPhases P w i = Drift.classPhases (diagDrift m) P w (wordPos w i) := by
    unfold sameClassPhases
    rw [hd]
  rwa [hs] at h1

/-! ## 3. `BotOccupied` is exactly "the bottom layer saturates all `m` lanes" -/

theorem botOccupied_exists_phase {m P : Nat} {w : Nat → Bool}
    (_h : ConsistentWord P w) (hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    (hb : BotOccupied m P w) (r : Nat) (_hr : r < m) :
    ∃ i, i < P ∧ layer (wordPos w i) = botLayer P w ∧
      (wordPos w i).1 % (m : Int) = (r : Int) % (m : Int) := by
  have hlv : layer (wordDrift P w) = 0 := by
    rw [hd]; exact layer_diagDrift m
  have hne := hb (r : Int)
  cases hcl : Drift.classPhases (diagDrift m) P w (laneCell (botLayer P w) (r : Int)) with
  | nil => rw [hcl] at hne; simp at hne
  | cons i t =>
    have hi : i ∈ Drift.classPhases (diagDrift m) P w
        (laneCell (botLayer P w) (r : Int)) := by
      rw [hcl]; simp
    obtain ⟨hiP, hsc⟩ := Drift.mem_classPhases.mp hi
    have hsc' : Drift.SameClass (wordDrift P w) (wordPos w i)
        (laneCell (botLayer P w) (r : Int)) := by
      rw [hd]; exact hsc
    have hlay : layer (wordPos w i) = botLayer P w := by
      have h1 : layer (wordPos w i) = layer (laneCell (botLayer P w) (r : Int)) :=
        TwoCellDiagonal.layer_eq_of_sameClass hlv hsc'
      rwa [layer_laneCell] at h1
    refine ⟨i, hiP, hlay, ?_⟩
    have hmod := ((sameClass_diagDrift_iff hm (wordPos w i)
      (laneCell (botLayer P w) (r : Int))).mp hsc).2
    simpa [laneCell] using hmod

theorem botOccupied_imp_botPhases_ge_m {m P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    (hb : BotOccupied m P w) :
    m ≤ (layerPhases P w (botLayer P w)).length := by
  classical
  have key : ∀ r : Nat, r < m → ∃ i, i < P ∧ layer (wordPos w i) = botLayer P w ∧
      (wordPos w i).1 % (m : Int) = (r : Int) % (m : Int) :=
    fun r hr => botOccupied_exists_phase h hm hd hb r hr
  let pick : Nat → Nat := fun r => if hr : r < m then Classical.choose (key r hr) else 0
  have hpick : ∀ r : Nat, r < m → pick r < P ∧ layer (wordPos w (pick r)) = botLayer P w ∧
      (wordPos w (pick r)).1 % (m : Int) = (r : Int) % (m : Int) := by
    intro r hr
    have hspec := Classical.choose_spec (key r hr)
    simpa [pick, dite_eq_left hr] using hspec
  have hinj : ∀ a ∈ List.range m, ∀ b ∈ List.range m, pick a = pick b → a = b := by
    intro a ha b hb' heq
    have ha' : a < m := List.mem_range.mp ha
    have hb2 : b < m := List.mem_range.mp hb'
    obtain ⟨_, _, hma⟩ := hpick a ha'
    obtain ⟨_, _, hmb⟩ := hpick b hb2
    have hmodnat : ((a : Nat) : Int) % (m : Int) = ((b : Nat) : Int) % (m : Int) := by
      rw [← hma, ← hmb, heq]
    have hlt_a : ((a : Nat) : Int) < (m : Int) := by exact_mod_cast ha'
    have hlt_b : ((b : Nat) : Int) < (m : Int) := by exact_mod_cast hb2
    have h1 : ((a : Nat) : Int) % (m : Int) = (a : Int) :=
      Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le a) hlt_a
    have h2 : ((b : Nat) : Int) % (m : Int) = (b : Int) :=
      Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le b) hlt_b
    rw [h1, h2] at hmodnat
    exact_mod_cast hmodnat
  have hnd : ((List.range m).map pick).Nodup :=
    nodup_map_of_inj hinj List.nodup_range
  have hsub : ∀ x ∈ (List.range m).map pick, x ∈ layerPhases P w (botLayer P w) := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hP, hl, _⟩ := hpick r (List.mem_range.mp hr)
    exact mem_layerPhases.mpr ⟨hP, hl⟩
  have hle := hnd.length_le_of_subset hsub
  rwa [List.length_map, List.length_range] at hle

theorem botOccupied_imp_botPhases_eq_m {m P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    (hb : BotOccupied m P w) :
    (layerPhases P w (botLayer P w)).length = m := by
  have h1 := botOccupied_imp_botPhases_ge_m h hm hd hb
  have h2 := botPhases_length_le_m h hm hd
  omega

/-! ## 4. The reduction `c <= b` -/

theorem botPhases_length_pos {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) :
    0 < (layerPhases P w (botLayer P w)).length := by
  obtain ⟨i, hi, hb⟩ := exists_botLayer_phase (w := w) h.pos_period
  exact layerPhases_length_pos ⟨i, hi, hb⟩

theorem topPhases_length_pos {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) :
    0 < (layerPhases P w (topLayer P w)).length := by
  obtain ⟨i, hi, ht⟩ := exists_topLayer_phase (w := w) h.pos_period
  exact layerPhases_length_pos ⟨i, hi, ht⟩

/-- `BotOccupied` makes the top/bottom phase counts comparable. -/
theorem c_le_b_of_botOccupied {m P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    (hb : BotOccupied m P w) :
    (layerPhases P w (topLayer P w)).length ≤
      (layerPhases P w (botLayer P w)).length := by
  have h1 := topPhases_length_le_m h hm hd
  have h2 := botOccupied_imp_botPhases_ge_m h hm hd hb
  omega

end S42
end LangtonsAnt

#print axioms LangtonsAnt.S42.botClass_length_eq_one
#print axioms LangtonsAnt.S42.topClass_length_eq_one
#print axioms LangtonsAnt.S42.botPhase_lane_inj
#print axioms LangtonsAnt.S42.topPhase_lane_inj
#print axioms LangtonsAnt.S42.botPhases_length_le_m
#print axioms LangtonsAnt.S42.topPhases_length_le_m
#print axioms LangtonsAnt.S42.botOccupied_imp_botPhases_ge_m
#print axioms LangtonsAnt.S42.botOccupied_imp_botPhases_eq_m
#print axioms LangtonsAnt.S42.c_le_b_of_botOccupied
