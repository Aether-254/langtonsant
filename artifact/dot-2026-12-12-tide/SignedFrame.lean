import OddLedger
import WallPrice

/-!
# Removing the sign of a diagonal word without changing the span

A consistent word need not have positive horizontal drift. Realize it
as a north-facing highway, recover its full transverse band exactly,
and choose a new heading in that orbit. The new word keeps both the
period and the width, without a monotonicity assumption on any estimate.
-/
namespace LangtonsAnt.DiagonalFrame
open OddTransit OddTransit.Wall TwoCellDiagonal
variable {P : Nat} {r : Nat → Bool}

theorem signed_realization (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    ∃ s, FiniteSupport s.board ∧ HighwayFrom s 0 P (wordDrift P r) ∧
      s.dir=.north ∧ (∀ n, readColor s n = r (n%P)) ∧
      Exact s 0 (wordDrift P r) (layerWidth P r) := by
  have hk := lanes h hz
  have he : (wordDrift P r).1.natAbs=(wordDrift P r).2.natAbs := by
    unfold layer weight at hz;omega
  have hn : (wordDrift P r).1 ≠ (wordDrift P r).2 := by
    unfold layer weight at hz;omega
  obtain ⟨s,hf,hh,hr⟩ := h.realizable h.period_pos
  have hwrd : (fun i => readColor s (0+i)) = repeatWord P r := by
    funext i
    rw [Nat.zero_add,hr];rfl
  have hdir : s.dir=.north := by
    have ht := UnitDiagonal.wordDrift_of_highway hh
    rw [hwrd,repeatWord_drift,run_zero] at ht
    have hx := congrArg Prod.fst ht
    have hy := congrArg Prod.snd ht
    cases hsd : s.dir <;> simp [hsd,inverseRotation,rotatePoint] at hx hy ⊢ <;> omega
  have e (i : Nat) (hi : i < P) :
      DiagonalFrame.transverse (wordDrift P r) (run s (0+i)).pos =
        layer (wordPos r i) + layer s.pos := by
    have ha := DiagonalFrame.aligned_wordPos s 0 i
    rw [hwrd,run_zero,hdir] at ha
    have hw' : wordPos (repeatWord P r) i = wordPos r i :=
      congrArg Prod.fst (repeatWord_trace r (Nat.le_of_lt hi))
    rw [hw'] at ha
    have het (p : Point) : DiagonalFrame.transverse (wordDrift P r) p = layer p := by
      unfold DiagonalFrame.transverse
      rw [ite_eq_right hn];rfl
    rw [het,ha]
    simp [layer,weight,negPoint,addPoint,rotatePoint,inverseRotation];omega
  obtain ⟨i,hi,ei⟩ := exists_topLayer_phase (w:=r) h.period_pos
  obtain ⟨j,hj,ej⟩ := exists_botLayer_phase (w:=r) h.period_pos
  refine ⟨s,hf,hh,hdir,hr,botLayer P r + layer s.pos,?_,?_,?_⟩
  · intro n hn
    obtain ⟨a,ha,ea⟩ := fold hh h.period_pos he hn
    rw [ea,e a ha]
    have := botLayer_le_layer (w:=r) ha
    have := layer_le_topLayer (w:=r) ha
    unfold layerWidth
    omega
  · exact ⟨0+j,Nat.zero_le _,by rw [e j hj,ej]⟩
  · exact ⟨0+i,Nat.zero_le _,by rw [e i hi,ei];unfold layerWidth;omega⟩

theorem normalize (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    ∃ w, ConsistentWord P w ∧
      wordDrift P w = (((wordDrift P r).1.natAbs:Int),-((wordDrift P r).1.natAbs:Int)) ∧
      layerWidth P w=layerWidth P r := by
  have := lanes h hz
  obtain ⟨s,hf,hh,_,_,he⟩ := signed_realization h hz
  apply (exists_iff (k:=(wordDrift P r).1.natAbs) (by omega) P (layerWidth P r)).mp
  exact ⟨s,0,_,hf,hh,rfl,by unfold layer weight at hz;omega,he⟩

end LangtonsAnt.DiagonalFrame
