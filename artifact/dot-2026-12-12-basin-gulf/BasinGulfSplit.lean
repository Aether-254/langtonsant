import BasinGulfSeries

/-!
# Exact alternatives for a nonstandard capped trajectory

One fixed physical rotation and sign work for the whole statement.
There is either unbounded negative rank with paired endpoint/anchor
ranks descending along a selected sequence, or a bounded interval
of ranks with fixed recurring extremal ranks in opposite frames.
-/
namespace LangtonsAnt.Basin.Gulf
open Reed Grid

def Outcome (s : State) (w : Nat) (q : Bool) :=
  (Abyss s q ∧ Sinks s w q) ∨ ∃ L H, Paired s w q L H

def Witness (s : State) (w : Nat) :=
  ∃ r q, Gone (rotateState r s) q ∧ Outcome (rotateState r s) w q

variable {s : State} {w : Nat} {q : Bool} {L H : Int}

theorem incompatible (a : Abyss s q) (p : Paired s w q L H) : False := by
  obtain ⟨B,_,hb⟩ := p.bounded
  obtain ⟨n,hn⟩ := a (B-1)
  have := hb n
  omega

theorem twice (r t : Direction) (s : State) :
    rotateState r (rotateState t s)=rotateState (rotateDir r t) s := by
  cases s with
  | mk b p d =>
    cases r <;> cases t <;> cases d <;>
      simp [rotateState,rotatePoint,rotateDir,Direction.left,Direction.right,inverseRotation]

theorem witness (h : Cap s w) (hw : w≤11) (hf : FiniteSupport s.board)
    (hn : ¬EventuallyStandard s) : Witness s w := by
  obtain ⟨r,q,g⟩ := escape h
  have hc := h.rotate r
  have hr := finiteSupport_rotate hf r
  rcases band_or_abyss (rotateState r s) q with b|a|a
  · exact ⟨r,q,g,.inr (pair hc hw hr g (fun hs => hn (restore hs)) b)⟩
  · exact ⟨r,q,g,.inl ⟨a,sinks hc hw hr g a⟩⟩
  refine ⟨rotateDir (Grid.roll q) r,!q,?_⟩
  rw [←twice]
  exact ⟨g.turn,.inl ⟨a,sinks (hc.rotate _) hw (finiteSupport_rotate hr _) g.turn a⟩⟩

theorem Witness.nonstandard (h : Witness s w) : ¬EventuallyStandard s := by
  intro hs
  obtain ⟨r,q,_,⟨_,d⟩|⟨_,_,p⟩⟩ := h
  · exact (Samples.records d).nonstandard (Reed.rotate hs r)
  exact p.nonstandard (Reed.rotate hs r)

theorem witness_iff (h : Cap s w) (hw : w≤11) (hf : FiniteSupport s.board) :
    Witness s w ↔ ¬EventuallyStandard s :=
  ⟨Witness.nonstandard,witness h hw hf⟩

theorem tail_iff_witness (hw : w≤11) (hf : FiniteSupport s.board) :
    Tail s w ∧ ¬EventuallyStandard s ↔
      ∃ T, Cap (run s T) w ∧ Witness (run s T) w := by
  constructor
  · rintro ⟨⟨T,h⟩,hn⟩
    exact ⟨T,h,witness h hw (finiteSupport_run _ hf _) (fun hs => hn (EventuallyStandard.of_run hs))⟩
  rintro ⟨T,h,d⟩
  exact ⟨⟨T,h⟩,fun hs => d.nonstandard (hs.run T)⟩

end LangtonsAnt.Basin.Gulf
