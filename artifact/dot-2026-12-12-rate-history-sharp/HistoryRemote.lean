import HistoryShift

/-!
# A future escape on the unmodified trajectory chooses the wall
-/
namespace LangtonsAnt.FinitePassage.Span.History

/-- The finite rectangle is used only for escape, not as a restriction
    on the support or the future path. -/
private def sites (p : Box) : List Point :=
  (List.range ((p.b-p.a).toNat+1)).flatMap (fun i : Nat =>
    (List.range ((p.d-p.c).toNat+1)).map (fun j : Nat => (p.a+i,p.c+j)))

private theorem contains {p : Box} {z : Point}
    (h : (p.a≤z.1 ∧ z.1≤p.b) ∧ p.c≤z.2 ∧ z.2≤p.d) :
    z∈sites p := by
  apply List.mem_flatMap.mpr
  refine ⟨(z.1-p.a).toNat,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
  exact ⟨(z.2-p.c).toNat,List.mem_range.mpr (by omega),Prod.ext (by dsimp;omega) (by dsimp;omega)⟩

theorem remote (s : State) (p q : Box) (T : Nat) :
    ∃ U≥T, ¬Covers p (fronts s q U) := by
  obtain ⟨U,hU,h⟩ := escapes_finite_set_after s (sites p) T
  refine ⟨U,hU,fun he => h (contains ?_)⟩
  have hx := head s q.a q.b U
  have hy := head (rotateState .east s) q.c q.d U
  rw [rotate_run] at hy
  change westEnd (rotateState .east s) q.c U≤(run s U).pos.2 ∧
    (run s U).pos.2≤eastEnd (rotateState .east s) q.d U at hy
  dsimp only [Covers,fronts] at he
  omega

/-- The first comparison box is *exactly* the supplied observation's
    historical hull at T. The second pads one side outward by n. -/
theorem crossing (s : State) (z : Box) (T n : Nat) :
    let p := fronts s z T
    ∃ q, Shift p q n ∧ distance s p q T=n ∧
      ∃ U≥T, fronts s p U=fronts s q U := by
  let p := fronts s z T
  obtain ⟨U,hU,ho⟩ := remote s (fatten p n) z T
  obtain ⟨q,hq,hc⟩ := choose_wall (growing s z hU) ho
  have hp : Covers p (fronts s z T) := by dsimp [p,Covers];omega
  have hh := hq.covers
  refine ⟨q,hq,?_,U,hU,?_⟩
  · change distance s p q T=n
    rw [distance,intact hp,intact hh,hq.cost]
  exact (caught (expands s z T) (growing s z hU)).trans
    (caught (hh.trans (expands s z T)) hc).symm

end LangtonsAnt.FinitePassage.Span.History

#print axioms LangtonsAnt.FinitePassage.Span.History.remote
#print axioms LangtonsAnt.FinitePassage.Span.History.crossing
