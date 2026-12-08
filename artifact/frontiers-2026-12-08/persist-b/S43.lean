import S42

/-!
# S43 — Round 123 (track B): the pigeonhole converse, and extreme layers are odd classes

This file continues `S42` (which is self-contained on top of the tracked module
`DiagonalRankZeroLane`) with three groups of results.  All layer counts below
are stated with `S42.layerPhases`, which is *definitionally* the repository's
`LangtonsAnt.layerPhases` (`S43.layerPhases_eq_repo` is `rfl`).

## 1. `BotOccupied` is *exactly* "the bottom layer saturates all `m` lanes"

`S42.botOccupied_imp_botPhases_eq_m` gave `BotOccupied m P w -> b = m`, where
`b = (layerPhases P w (botLayer P w)).length`.  The converse needs the
pigeonhole step "a `Nodup` list of length `m` whose entries all lie in `[0, m)`
contains every `r < m`" (`mem_of_nodup_length` below, proved from the
`Nodup.length_le_of_subset` bound applied to the enlarged list `r :: l`).
Together:

  `botOccupied_iff_botPhases_eq_m :  BotOccupied m P w  <->  b = m`

## 2. Every extreme-layer phase is an odd class ⇒ `b + c <= wordGrowth`

`TwoCellDiagonal.{top,bot}Layer_phase_rigid_of_layer_zero` says every phase on
the top (resp. bottom) layer has `stableRank = 0` and lies in `oddClassReps`.
`oddClassReps` is `Nodup` and `wordGrowth P w = (oddClassReps P w).length`
(`wordGrowth = |O|`, the number of odd-multiplicity translation classes), so

  `topBotPhases_sum_le_wordGrowth :  b + c <= wordGrowth P w`.

Combined with `ConsistentWord.four_dvd_growth` (`4 | wordGrowth`) and with the
`S42` bounds `b <= m`, `c <= m` this is the counting core the campaign's
`c <= b` target was missing (see the Round 123 report,
`research/persist-B-diagonal-m3-2026-11-22.md` §125).

## 3. The exact step structure at the extreme layers

At a top phase the ant arrives `.east` and leaves `.south`; at a bottom phase it
arrives `.west` and leaves `.north` (`...phase_rigid_of_layer_zero`).  Reading
those off `layer_wordPos_{next,prev}Phase_of_layer_zero` yields the *port*
structure on which the lane-cylinder flow model of the Round 123 probes is
built:

  `topPhase_next_layer`, `topPhase_prev_layer` : both neighbours of a top phase
  live on layer `topLayer - 1`;
  `botPhase_next_layer`, `botPhase_prev_layer` : both neighbours of a bottom
  phase live on layer `botLayer + 1`.

Everything is checked by the Lean kernel only (no `sorry`, no `axiom`, no
`native_decide`); the headline theorems are axiom-audited at the end.
-/

namespace LangtonsAnt
namespace S43

open DiagonalMultipleLanes

/-- `S42.layerPhases` *is* the repository's `layerPhases` (both are
`(List.range P).filter (fun i => decide (layer (wordPos w i) = t))`). -/
theorem layerPhases_eq_repo (P : Nat) (w : Nat → Bool) (t : Int) :
    S42.layerPhases P w t = layerPhases P w t := rfl

/-! ## 0. A pigeonhole list lemma -/

/-- A `Nodup` list of `Nat`s of length `m` whose entries are all `< m` contains
every `r < m`.  (Pigeonhole by contradiction: `r :: l` would then be a `Nodup`
list of length `m + 1` sitting inside `range m`.) -/
theorem mem_of_nodup_length {m : Nat} {l : List Nat}
    (hnd : l.Nodup) (hsub : ∀ x ∈ l, x < m) (hlen : l.length = m) :
    ∀ r, r < m → r ∈ l := by
  intro r hr
  by_cases hmem : r ∈ l
  · exact hmem
  · exfalso
    have hnd' : (r :: l).Nodup := List.nodup_cons.mpr ⟨hmem, hnd⟩
    have hsub' : ∀ x ∈ (r :: l), x ∈ List.range m := by
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · subst h; exact List.mem_range.mpr hr
      · exact List.mem_range.mpr (hsub x h)
    have h1 := hnd'.length_le_of_subset hsub'
    rw [List.length_cons, hlen, List.length_range] at h1
    omega

/-- `Nodup` for an append, from pointwise disjointness (core lemmas only). -/
theorem nodup_append_of_forall_not_mem {α : Type} {l₁ l₂ : List α}
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (hd : ∀ x ∈ l₁, x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using hnd₂
  | cons a t ih =>
    rw [List.nodup_cons] at hnd₁
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hnd₁.2 (fun x hx => hd x (by simp [hx]))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hnd₁.1 h
    · exact hd a (by simp) h

/-! ## 1. `b = m` implies `BotOccupied`, and the biconditional -/

theorem botPhases_eq_m_imp_botOccupied {m P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    (hlen : (S42.layerPhases P w (botLayer P w)).length = m) :
    S42.BotOccupied m P w := by
  have hmne : (m : Int) ≠ 0 := by omega
  intro r
  -- the lane residues of the bottom phases: `Nodup`, of length `m`, all `< m`
  have hres_nd : ((S42.layerPhases P w (botLayer P w)).map (S42.laneResidue m w)).Nodup := by
    have hinj : ∀ a ∈ S42.layerPhases P w (botLayer P w),
        ∀ b ∈ S42.layerPhases P w (botLayer P w),
          S42.laneResidue m w a = S42.laneResidue m w b → a = b := by
      intro a ha b hb heq
      obtain ⟨haP, hab⟩ := S42.mem_layerPhases.mp ha
      obtain ⟨hbP, hbb⟩ := S42.mem_layerPhases.mp hb
      exact S42.botPhase_lane_inj h hm hd haP hbP hab hbb
        (S42.laneResidue_eq_iff hm |>.mp heq)
    exact S42.nodup_map_of_inj hinj (S42.layerPhases_nodup P w (botLayer P w))
  have hres_sub : ∀ x ∈ (S42.layerPhases P w (botLayer P w)).map (S42.laneResidue m w),
      x < m := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact S42.laneResidue_lt hm i
  have hres_len : ((S42.layerPhases P w (botLayer P w)).map (S42.laneResidue m w)).length
      = m := by
    rw [List.length_map, hlen]
  have hrn_nonneg : 0 ≤ r % (m : Int) := Int.emod_nonneg _ hmne
  obtain ⟨rn, hrn⟩ : ∃ rn : Nat, (rn : Int) = r % (m : Int) :=
    ⟨(r % (m : Int)).toNat, Int.toNat_of_nonneg hrn_nonneg⟩
  have hrn_lt : rn < m := by
    have hlt : r % (m : Int) < (m : Int) := Int.emod_lt_of_pos _ (by omega)
    omega
  have hmem := mem_of_nodup_length hres_nd hres_sub hres_len rn hrn_lt
  obtain ⟨i, hiPhase, hiRes⟩ := List.mem_map.mp hmem
  obtain ⟨hiP, hiLayer⟩ := S42.mem_layerPhases.mp hiPhase
  have hxmod : (wordPos w i).1 % (m : Int) = r % (m : Int) := by
    have hnn : 0 ≤ (wordPos w i).1 % (m : Int) := Int.emod_nonneg _ hmne
    have hcast : ((S42.laneResidue m w i : Nat) : Int) = (wordPos w i).1 % (m : Int) :=
      Int.toNat_of_nonneg hnn
    rw [hiRes] at hcast
    rw [hrn] at hcast
    exact hcast.symm
  have hsc : Drift.SameClass (diagDrift m) (wordPos w i) (laneCell (botLayer P w) r) :=
    (sameClass_diagDrift_iff hm (wordPos w i) (laneCell (botLayer P w) r)).mpr
      ⟨by rw [layer_laneCell]; exact hiLayer, by simpa [laneCell] using hxmod⟩
  exact Nat.pos_iff_ne_zero.mp (List.length_pos_of_mem (Drift.mem_classPhases.mpr ⟨hiP, hsc⟩))

/-- `BotOccupied` is exactly "the bottom layer carries `m` phases" (one per lane). -/
theorem botOccupied_iff_botPhases_eq_m {m P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hm : 0 < m) (hd : wordDrift P w = diagDrift m) :
    S42.BotOccupied m P w ↔ (S42.layerPhases P w (botLayer P w)).length = m :=
  ⟨fun hb => S42.botOccupied_imp_botPhases_eq_m h hm hd hb,
   fun hb => botPhases_eq_m_imp_botOccupied h hm hd hb⟩

/-! ## 2. Extreme-layer phases are odd classes ⇒ `b + c <= wordGrowth` -/

theorem topBotPhases_sum_le_wordGrowth {m P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (_hm : 0 < m) (hd : wordDrift P w = diagDrift m) :
    (S42.layerPhases P w (topLayer P w)).length +
      (S42.layerPhases P w (botLayer P w)).length ≤ wordGrowth P w := by
  have hlv : layer (wordDrift P w) = 0 := by
    rw [hd]; exact layer_diagDrift m
  have hne : topLayer P w ≠ botLayer P w := by
    have hw := TwoCellDiagonal.layerWidth_ge_two_of_layer_zero h hlv
    unfold layerWidth at hw
    omega
  have hdisj : ∀ x ∈ S42.layerPhases P w (topLayer P w),
      x ∉ S42.layerPhases P w (botLayer P w) := by
    intro x hx hx'
    obtain ⟨-, hxt⟩ := S42.mem_layerPhases.mp hx
    obtain ⟨-, hxb⟩ := S42.mem_layerPhases.mp hx'
    exact hne (hxt.symm.trans hxb)
  have hnd : ((S42.layerPhases P w (topLayer P w)) ++
      (S42.layerPhases P w (botLayer P w))).Nodup :=
    nodup_append_of_forall_not_mem
      (S42.layerPhases_nodup P w (topLayer P w))
      (S42.layerPhases_nodup P w (botLayer P w)) hdisj
  have hsub : ∀ x ∈ ((S42.layerPhases P w (topLayer P w)) ++
      (S42.layerPhases P w (botLayer P w))), x ∈ oddClassReps P w := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨hxP, hxT⟩ := S42.mem_layerPhases.mp hx
      exact (TwoCellDiagonal.topLayer_phase_rigid_of_layer_zero h hlv hxP hxT).2.2.2.2.2.2.2.1
    · obtain ⟨hxP, hxB⟩ := S42.mem_layerPhases.mp hx
      exact (TwoCellDiagonal.botLayer_phase_rigid_of_layer_zero h hlv hxP hxB).2.2.2.2.2.2.2.1
  have hle := hnd.length_le_of_subset hsub
  rw [List.length_append] at hle
  simpa [wordGrowth] using hle

/-! ## 3. Port structure of the extreme layers -/

theorem topPhase_next_layer {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hlv : layer (wordDrift P w) = 0)
    {i : Nat} (hi : i < P) (htop : layer (wordPos w i) = topLayer P w) :
    layer (wordPos w (nextPhase P i)) = topLayer P w - 1 := by
  have hout := (TwoCellDiagonal.topLayer_phase_rigid_of_layer_zero h hlv hi htop).2.2.2.1
  have hstep := TwoCellDiagonal.layer_wordPos_nextPhase_of_layer_zero hlv hi
  rw [htop, hout] at hstep
  simp only [layerDelta] at hstep
  omega

theorem topPhase_prev_layer {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hlv : layer (wordDrift P w) = 0)
    {i : Nat} (hi : i < P) (htop : layer (wordPos w i) = topLayer P w) :
    layer (wordPos w (prevPhase P i)) = topLayer P w - 1 := by
  have hin := (TwoCellDiagonal.topLayer_phase_rigid_of_layer_zero h hlv hi htop).2.2.1
  have hstep := TwoCellDiagonal.layer_wordPos_prevPhase_of_layer_zero h.1 hlv hi
  rw [htop, hin] at hstep
  simp only [layerDelta] at hstep
  omega

theorem botPhase_next_layer {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hlv : layer (wordDrift P w) = 0)
    {i : Nat} (hi : i < P) (hbot : layer (wordPos w i) = botLayer P w) :
    layer (wordPos w (nextPhase P i)) = botLayer P w + 1 := by
  have hout := (TwoCellDiagonal.botLayer_phase_rigid_of_layer_zero h hlv hi hbot).2.2.2.1
  have hstep := TwoCellDiagonal.layer_wordPos_nextPhase_of_layer_zero hlv hi
  rw [hbot, hout] at hstep
  simp only [layerDelta] at hstep
  omega

theorem botPhase_prev_layer {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hlv : layer (wordDrift P w) = 0)
    {i : Nat} (hi : i < P) (hbot : layer (wordPos w i) = botLayer P w) :
    layer (wordPos w (prevPhase P i)) = botLayer P w + 1 := by
  have hin := (TwoCellDiagonal.botLayer_phase_rigid_of_layer_zero h hlv hi hbot).2.2.1
  have hstep := TwoCellDiagonal.layer_wordPos_prevPhase_of_layer_zero h.1 hlv hi
  rw [hbot, hin] at hstep
  simp only [layerDelta] at hstep
  omega

/-! ## 4. The residual case for `m = 2`

For `m = 2` the `S42` bounds give `1 <= b, c <= 2`, so the campaign's target
`c <= b` can only fail in the single configuration `b = 1`, `c = 2`.  This is
the *entire* remaining content of `c <= b` at `m = 2` (the drift of the
kernel-certified `stdHighwaySE`).

**Warning (Round 123, §125.5 of the report).** That residual configuration is
*not* removable from `(N)` (`ConsistentWord.class_turn_counts`) plus the
anti-diagonal geometry: `s123_hunt.py` / `s123_cex.py` exhibit a genuine single
closed walk with drift `(2,-2)`, span `6`, `P = 68`, `b = 1`, `c = 2`, no
self-intersection pathology, extreme classes singleton, and `(N)` satisfied on
every one of its `13` translation classes.  It is excluded only by the
*pointwise* law `w i = (Drift.stableRank P w i % 2 = 1)`
(`Drift.consistentWord_stableRank_color`), which it violates at `28` of `68`
phases.  So `c_le_b_or_residual_two` is a genuine reduction but not a route to
`c <= b`: the proof must use the rank order inside a class, not the class
parities. -/

theorem c_le_b_or_residual_two {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = diagDrift 2) :
    (S42.layerPhases P w (topLayer P w)).length ≤
        (S42.layerPhases P w (botLayer P w)).length ∨
      ((S42.layerPhases P w (botLayer P w)).length = 1 ∧
        (S42.layerPhases P w (topLayer P w)).length = 2) := by
  have hb2 : (S42.layerPhases P w (botLayer P w)).length ≤ 2 :=
    S42.botPhases_length_le_m h (m := 2) (by omega) hd
  have hc2 : (S42.layerPhases P w (topLayer P w)).length ≤ 2 :=
    S42.topPhases_length_le_m h (m := 2) (by omega) hd
  have hb1 : 0 < (S42.layerPhases P w (botLayer P w)).length :=
    S42.botPhases_length_pos h
  by_cases hle : (S42.layerPhases P w (topLayer P w)).length ≤
      (S42.layerPhases P w (botLayer P w)).length
  · exact Or.inl hle
  · exact Or.inr ⟨by omega, by omega⟩

/-- Growth form of the extreme-layer count: `b + c <= wordGrowth`, and
`wordGrowth` is a multiple of `4`. -/
theorem topBotPhases_sum_le_wordGrowth_and_four_dvd {m P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hm : 0 < m) (hd : wordDrift P w = diagDrift m) :
    (S42.layerPhases P w (topLayer P w)).length +
        (S42.layerPhases P w (botLayer P w)).length ≤ wordGrowth P w ∧
      wordGrowth P w % 4 = 0 :=
  ⟨topBotPhases_sum_le_wordGrowth h hm hd, h.growth_mod_four⟩

end S43
end LangtonsAnt

#print axioms LangtonsAnt.S43.mem_of_nodup_length
#print axioms LangtonsAnt.S43.botPhases_eq_m_imp_botOccupied
#print axioms LangtonsAnt.S43.botOccupied_iff_botPhases_eq_m
#print axioms LangtonsAnt.S43.topBotPhases_sum_le_wordGrowth
#print axioms LangtonsAnt.S43.topPhase_next_layer
#print axioms LangtonsAnt.S43.topPhase_prev_layer
#print axioms LangtonsAnt.S43.botPhase_next_layer
#print axioms LangtonsAnt.S43.botPhase_prev_layer
#print axioms LangtonsAnt.S43.c_le_b_or_residual_two
#print axioms LangtonsAnt.S43.topBotPhases_sum_le_wordGrowth_and_four_dvd
