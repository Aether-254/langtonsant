import OuterPatch
import OuterCertificate
import LowSeventeen

/-!
## An eighteen-mark excess for a standard reversed core

The comparison trajectory runs from the persistent marks in reverse
pose. Standard behavior is not required of the original trajectory.
A cap of 17 would force the persistent core to consist of one mark,
and that singleton comparison would have to be nonstandard.
-/
namespace LangtonsAnt.LowBlack
open VirginCorner Notch Caps

theorem Cluster.aligned_eighteen {s : State} {k T : Nat} {d : Direction} {p : Point}
    (c : Cluster s k) (hf : FiniteSupport s.board) (h : Aligned (back c.core) d p T) :
    c.marks.length+18 ≤ k := by
  apply Nat.le_of_not_lt
  intro hk
  obtain ⟨_,_,_,_,hh,_⟩ := WideNotch.residue WideNotch.certified c hf
    (d := d) (p := p) (T := T) (m := 17) h (by omega)
  exact OuterCap.impossible OuterCap.accepted OuterCap.complete hh (Nat.le_refl _)

theorem Cluster.standard_eighteen {s : State} {k : Nat} (c : Cluster s k)
    (hf : FiniteSupport s.board) (he : EventuallyStandard (back c.core)) :
    c.marks.length+18 ≤ k := by
  obtain ⟨T,_,_,ht⟩ := he
  obtain ⟨d,p,h⟩ := standard_chart ht.2
  exact c.aligned_eighteen hf (T := T) (d := d) (p := p) h

theorem Cluster.seventeen_obstruction {s : State} (c : Cluster s 17) (hf : FiniteSupport s.board) :
    ∃ q, c.marks = [q] ∧ ¬ EventuallyStandard (back c.core) := by
  obtain ⟨q,hq⟩ := c.seventeen_singleton hf
  refine ⟨q,hq,fun h => ?_⟩
  have := c.standard_eighteen hf h
  rw [hq,List.length_cons,List.length_nil] at this
  omega

theorem eventual_eighteen_of_single (s : State)
    (h : ∀ p d q, EventuallyStandard (one p d q)) : Floor s 18 := by
  by_cases hf : FiniteSupport s.board
  · apply floor_of_no_cluster hf
    intro c
    obtain ⟨q,hq,hn⟩ := c.seventeen_obstruction hf
    have hh : c.core = one c.pos c.dir q := by simp [Cluster.core,one,hq]
    apply hn
    rw [hh]
    exact h (back c.core).pos (back c.core).dir q
  · exact ⟨0,fun n _ xs hx => Nat.lt_of_not_le fun hl =>
      hf (finite_of_few (n := n) (k := 17) ⟨xs,hl,hx⟩)⟩

end LangtonsAnt.LowBlack
