import EightBounds

/-!
# A time-independent detector from the outer eight layers

No height- or width-classification hypothesis is used. Completeness
requires only the footprint inequalities for the standard block.
-/
namespace LangtonsAnt.Pigment.Eight
open Palette Seal
set_option maxHeartbeats 0
variable {s t : State} {ps : List Point} {n : Nat}

def signal (ps : List Point) : Bool :=
  [Direction.north,.east,.south,.west].any (fun r => look (ps.map (rotatePoint r)))

theorem signal_iff :
    signal ps=true ↔ ∃ r, look (ps.map (rotatePoint r))=true := by
  rw [signal,List.any_eq_true]
  constructor
  · rintro ⟨r,_,a⟩;exact ⟨r,a⟩
  rintro ⟨r,a⟩
  exact ⟨r,by cases r <;> simp,a⟩

theorem positive (seen : Shell 8 (run s n).board ps)
    (small : Fits s (extent ps)) (yes : signal ps=true) : EventuallyStandard s := by
  obtain ⟨u,rfl⟩ := finite_form (fits_finite small)
  obtain ⟨r,e⟩ := signal_iff.mp yes
  rw [←u.toState_run] at seen
  have view := seen.side r
  rw [←FiniteState.toState_rotate] at view
  have h : 2*radius (u.rotate r)≤extent (ps.map (rotatePoint r)) := by
    have g : extent (ps.map (rotatePoint r))=extent ps := extent_rotate r (proxy ps)
    rw [radius_rotate,g]
    exact fits_iff.mp small
  have a := look_sound view (rotate_later (u.toState_run n).symm r) h e
  rw [FiniteState.toState_rotate] at a
  obtain ⟨T,v,hv,hh⟩ := a
  have back := hh.rotate (inverseRotation r)
  rw [rotateState_inverse] at back
  refine ⟨T,_,?_,back⟩
  obtain ⟨x,y⟩ := v
  rcases hv with ⟨hx,hy⟩
  cases r <;> simp [DiagonalDrift,rotatePoint,inverseRotation] at hx hy ⊢ <;> omega

theorem bright (law : Footprint) (hf : FiniteSupport s.board) (hs : EventuallyStandard s) :
    ∃ M, ∀ n≥M, ∀ ps, Shell 8 (run s n).board ps → signal ps=true := by
  obtain ⟨u,rfl⟩ := finite_form hf
  obtain ⟨r,T,h⟩ := align hs
  rw [←FiniteState.toState_rotate] at h
  let f := u.rotate r
  obtain ⟨K,a⟩ := corridor law h (finiteSupport_run f.toState f.finiteSupport T)
  refine ⟨T+104*(K+2*radius f),?_⟩
  intro n j ps shown
  let k := (n-T)/104
  let i := (n-T)%104
  have l : K+2*radius f≤k := by unfold k;omega
  have b := a k (by omega) i (by unfold i;omega)
  have e : T+(104*k+i)=n := by unfold k i;omega
  have rel := rotate_later (u.toState_run n).symm r
  rw [←run_add,e,rel] at b
  rw [←u.toState_run] at shown
  have v := shown.side r
  rw [←FiniteState.toState_rotate] at v
  exact signal_iff.mpr ⟨r,b.detect v rel (by change 2*radius f≤k;omega)⟩

theorem large (hf : FiniteSupport s.board) (B : Nat) :
    ∃ M, ∀ n≥M, ∀ ps, Shell 8 (run s n).board ps → B≤extent ps := by
  obtain ⟨u,rfl⟩ := finite_form hf
  obtain ⟨M,a⟩ := late_size u B
  refine ⟨M,?_⟩
  intro n j ps view
  obtain ⟨xs,l⟩ := list_all (finiteSupport_run u.toState u.finiteSupport n)
  rw [view.extent l]
  exact Nat.le_of_lt (a n j _ l)

theorem stable (law : Footprint) (hf : FiniteSupport s.board) :
    ∃ M, ∀ n≥M, ∀ ps, Shell 8 (run s n).board ps →
      (signal ps=true ↔ EventuallyStandard s) := by
  by_cases hs : EventuallyStandard s
  · obtain ⟨M,h⟩ := bright law hf hs
    exact ⟨M,fun n j ps v => ⟨fun _ => hs,fun _ => h n j ps v⟩⟩
  obtain ⟨u,rfl⟩ := finite_form hf
  obtain ⟨M,g⟩ := large u.finiteSupport (2*radius u)
  refine ⟨M,?_⟩
  intro n j ps seen
  exact ⟨positive seen (fits_iff.mpr (g n j ps seen)),fun e => (hs e).elim⟩

theorem witness (law : Footprint) (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ n ps, Shell 8 (run s n).board ps ∧
      Fits s (extent ps) ∧ signal ps=true := by
  constructor
  · intro h
    obtain ⟨u,rfl⟩ := finite_form hf
    obtain ⟨N,g⟩ := large u.finiteSupport (2*radius u)
    obtain ⟨M,j⟩ := bright law u.finiteSupport h
    obtain ⟨xs,l⟩ := list_all (finiteSupport_run u.toState u.finiteSupport (M+N))
    have seen := bordered (d:=8) (by decide) l
    exact ⟨_,_,seen,fits_iff.mpr (g _ (by omega) _ seen),j _ (by omega) _ seen⟩
  rintro ⟨_,_,seen,old,yes⟩
  exact positive seen old yes

theorem transfer (law : Footprint) (hs : FiniteSupport s.board)
    (ht : FiniteSupport t.board) (h : EventuallyStandard s) :
    ∃ N, ∀ n≥N, ∀ ps, Shell 8 (run s n).board ps →
      ∀ m, Shell 8 (run t m).board ps → EventuallyStandard t := by
  obtain ⟨u,rfl⟩ := finite_form ht
  obtain ⟨B,b⟩ := large hs (2*radius u)
  obtain ⟨M,g⟩ := bright law hs h
  refine ⟨M+B,?_⟩
  intro n j ps a m e
  exact positive e (fits_iff.mpr (b n (by omega) _ a)) (g n (by omega) _ a)

#print axioms positive
#print axioms bright
#print axioms stable
#print axioms witness
#print axioms transfer
end LangtonsAnt.Pigment.Eight
