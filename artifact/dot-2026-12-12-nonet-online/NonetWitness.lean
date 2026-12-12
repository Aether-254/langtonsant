import NonetOnline

namespace LangtonsAnt.FreshPieces.CutSearch
open EastExcursionReplay

def exampleSeed : FiniteState := ⟨[(2,4)],(0,0),.north⟩

def tally (X : Int) (s : FiniteState) : Nat → FiniteState × Nat
  | 0 => (s,0)
  | n+1 =>
    let old := tally X s n
    let new := old.1.step
    (new,old.2+if old.1.pos.1 < X ∧ X ≤ new.pos.1 then 1 else 0)

theorem tally_exact (X : Int) (s : FiniteState) (n : Nat) :
    (tally X s n).1=s.run n ∧
      (tally X s n).2=(eastEntries X s.toState n).length := by
  induction n with
  | zero => simp [tally,eastEntries,FiniteState.run]
  | succ n ih =>
    simp only [tally,ih.1,ih.2,FiniteState.run,true_and]
    rw [Seven.Rendezvous.Online.eastEntries_succ]
    have p (k : Nat) : (run s.toState k).pos=(s.run k).pos := by
      rw [← FiniteState.toState_run]
      rfl
    rw [p,p]
    rfl

theorem tally_add (X : Int) (s : FiniteState) (n m : Nat) :
    tally X s (n+m) =
      ((tally X (tally X s n).1 m).1,
       (tally X s n).2+(tally X (tally X s n).1 m).2) := by
  induction m with
  | zero => simp [tally]
  | succ m ih =>
    rw [Nat.add_succ,tally,ih]
    simp only [tally]
    simp only [Nat.add_assoc]

theorem example_detected_of_observation
    (hex : (tally 5 exampleSeed 1775).1.pos.1=32 ∧
      (tally 5 exampleSeed 1775).2=9) :
    EventuallyStandard exampleSeed.toState := by
  obtain ⟨hx,ht⟩ := tally_exact 5 exampleSeed 1775
  obtain ⟨hp,hc⟩ := hex
  rw [ht] at hc
  have hpos := congrArg (fun (q : FiniteState) => q.pos.1) hx
  rw [hp] at hpos
  have he : 5+27≤(run exampleSeed.toState 1775).pos.1 := by
    rw [← FiniteState.toState_run]
    exact Int.le_of_eq hpos
  have hwhite : ∀ p : Point, 5≤p.1 → exampleSeed.toState.board p=false := by
    intro p hp
    unfold exampleSeed FiniteState.toState
    have hn : p≠(2,4) := by intro h;rw [h] at hp;omega
    simp [hn]
  rcases Nonet.sparse_cut (s:=exampleSeed.toState) (X:=5) (N:=1775)
      (by decide) hwhite he (by omega) with ⟨T,h⟩|⟨T,h⟩
  · exact ⟨T,(2,2),by unfold DiagonalDrift;decide,h⟩
  · exact ⟨T,(2,-2),by unfold DiagonalDrift;decide,h⟩

#print axioms tally_add
#print axioms example_detected_of_observation

end LangtonsAnt.FreshPieces.CutSearch
