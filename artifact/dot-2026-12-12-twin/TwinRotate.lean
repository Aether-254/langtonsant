import TwoCellDiagonalExtremal
import BlankHighway

/-!
# Exact span of any aligned standard word

A cyclic shift also rotates the heading. The southeast displacement
determines that heading, hence the transverse coordinate to measure.
Only the fixed reference block is evaluated.
-/
namespace LangtonsAnt.RankPorts.TwinWall

private theorem shifted (r u : Nat → Bool) (t : Nat)
    (he : ∀ i, r (t+i) = u i) (n : Nat) :
    wordTrace r (t+n) =
      (addPoint (wordPos r t) (rotatePoint (inDir r t) (wordPos u n)),
        rotateDir (inDir r t) (inDir u n)) := by
  induction n with
  | zero =>
    change wordTrace r t =
      (addPoint (wordPos r t) (rotatePoint (inDir r t) (0,0)),rotateDir (inDir r t) .north)
    rw [rotatePoint_zero,rotateDir_north]
    simp [addPoint,wordPos,inDir]
  | succ n ih =>
    rw [← Nat.add_assoc,wordTrace,ih,he]
    simp only [wordPos,inDir,wordTrace,rotatePoint_move,rotateDir_turn,move_addPoint]

private def rising (i : Nat) := layer (rotatePoint .west (wordPos certifiedColor i))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem reference :
    (List.range 104).all (fun i => decide (-2 ≤ rising i ∧ rising i ≤ 8)) = true ∧
    rising 6 = -2 ∧ rising 48 = 8 := by
  decide +kernel

theorem width_of_standard {r : Nat → Bool}
    (h : ConsistentWord 104 r) (hd : wordDrift 104 r = (2,-2))
    {t : Nat} (ht : t < 104) (he : ∀ i, r ((t+i)%104) = standardColor i) :
    layerWidth 104 r = 10 := by
  let u := repeatWord 104 r
  have hh (i : Nat) : u (t+i) = certifiedColor i :=
    (he i).trans (standardColor_eq_certifiedColor i)
  have hd' : inDir u t = .west := by
    have hp := congrArg Prod.fst (shifted u certifiedColor t hh 104)
    have hp' := congrArg Prod.fst (repeatWord_trace_period h.1 t)
    change wordPos u (t+104) = addPoint (wordPos u t)
      (rotatePoint (inDir u t) (wordDrift 104 certifiedColor)) at hp
    change wordPos u (t+104) = addPoint (wordDrift 104 r) (wordPos u t) at hp'
    rw [hd] at hp'
    rw [hp',Drift.standard_word_drift] at hp
    cases hx : inDir u t <;> simp [hx,addPoint,rotatePoint] at hp ⊢ <;> omega
  let L := layer (wordPos u t)
  have height (i : Nat) (hi : i < 104) :
      layer (wordPos r ((t+i)%104)) = L + rising i := by
    have hp := congrArg Prod.fst (shifted u certifiedColor t hh i)
    change wordPos u (t+i) = addPoint (wordPos u t)
      (rotatePoint (inDir u t) (wordPos certifiedColor i)) at hp
    rw [hd'] at hp
    have hj : layer (wordPos u (t+i)) = L + rising i := by
      rw [hp,TwoCellDiagonal.layer_eq_add]
      unfold L rising layer weight addPoint
      omega
    have hprefix {n : Nat} (hn : n < 104) : wordPos u n = wordPos r n :=
      congrArg Prod.fst (repeatWord_trace r (by omega : n ≤ 104))
    by_cases hti : t+i < 104
    · rw [Nat.mod_eq_of_lt hti,← hprefix hti]
      exact hj
    · let j := t+i-104
      have hj' : j < 104 := by unfold j;omega
      have hw : t+i = j+104 := by unfold j;omega
      have hp' := congrArg Prod.fst (repeatWord_trace_period h.1 j)
      change wordPos u (j+104) = addPoint (wordDrift 104 r) (wordPos u j) at hp'
      rw [hw,Nat.add_mod_right,Nat.mod_eq_of_lt hj',← hprefix hj']
      rw [hw,hp',hd,TwoCellDiagonal.layer_addPoint] at hj
      have hz : layer (2,-2) = 0 := rfl
      rw [hz,Int.zero_add] at hj
      exact hj
  have band (j : Nat) (hj : j < 104) :
      L-2 ≤ layer (wordPos r j) ∧ layer (wordPos r j) ≤ L+8 := by
    let i := (j+104-t)%104
    have hi : i < 104 := Nat.mod_lt _ (by decide)
    have heq : (t+i)%104 = j := by unfold i;omega
    have hh := height i hi
    rw [heq] at hh
    have hu := of_decide_eq_true (List.all_eq_true.mp reference.1 i (List.mem_range.mpr hi))
    omega
  obtain ⟨a,ha,ea⟩ := exists_topLayer_phase (w:=r) h.period_pos
  obtain ⟨b,hb,eb⟩ := exists_botLayer_phase (w:=r) h.period_pos
  have htop := (band a ha).2
  have hbot := (band b hb).1
  have ht' := layer_le_topLayer (w:=r) (Nat.mod_lt (t+48) (by decide : 0<104))
  have hb' := botLayer_le_layer (w:=r) (Nat.mod_lt (t+6) (by decide : 0<104))
  rw [height 48 (by decide),reference.2.2] at ht'
  rw [height 6 (by decide),reference.2.1] at hb'
  unfold layerWidth
  omega

end LangtonsAnt.RankPorts.TwinWall
