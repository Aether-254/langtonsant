import LoomTile
import LoomScan

/-!
# Realizing the two-port machine

A pair of ant updates from a vertical arrival consists of one
horizontal turn and one vertical turn. Both flips are in the
same row. No support or exterior-color hypothesis is used.
-/
namespace LangtonsAnt.Loom

theorem fire_cell (L Y : Int) (h v i s : Bool) (B : Board)
    (hg : (i && (dye h v (B (src L Y h i)) == s)) = false) :
    let j := choose i s (dye h v (B (src L Y h i)))
    let c := dye h v (B (dst L Y h j))
    fire (tile L Y h v B) s i =
      some ⟨tile L Y h v (flip (flip B (src L Y h i)) (dst L Y h j)),
        if j then !c else c != i,j⟩ := by
  dsimp only
  rw [tile_flip]
  cases i
  · cases hc : (dye h v (B (src L Y h false)) != s) <;>
      simp [tile,fire,choose,hc]
  · have h : (dye h v (B (src L Y h true)) == s) = false := hg
    simp only [tile,fire,choose,h,Bool.and_false,Bool.not_true,Bool.false_and,
      Bool.false_eq_true,ite_false,ite_true]

theorem axis (s : State) : (step s).dir.horizontal = !s.dir.horizontal := by
  cases d : s.dir <;> cases c : s.board s.pos <;> simp [step,d,c,turn,Direction.horizontal,
    Direction.left,Direction.right]

theorem vert_step {s : State} (h : s.dir.horizontal = true) : Vertical (step s) := by
  simp [Vertical,axis,h]

theorem vert_two {s : State} (hv : Vertical s) : Vertical (run s 2) := by
  apply vert_step (s:=step s)
  simp [axis,show s.dir.horizontal = false from hv]

theorem mid {s : State} (h : Vertical s) : (step s).pos.2 = s.pos.2 := by
  have hd : (step s).dir.horizontal = true := by
    simp [axis,show s.dir.horizontal = false from h]
  change (move s.pos (step s).dir).2 = _
  cases d : (step s).dir <;> simp [Direction.horizontal,d,move] at hd ⊢

theorem land {s : State} (h : s.dir.horizontal = true) :
    (step s).pos.1 = s.pos.1 ∧
    (step s).pos.2 = if down (step s) then s.pos.2 - 1 else s.pos.2 + 1 := by
  have hd := vert_step h
  unfold Vertical at hd
  change (move s.pos (step s).dir).1 = _ ∧ (move s.pos (step s).dir).2 = _
  cases d : (step s).dir <;> simp [down,Direction.horizontal,d,move] at hd ⊢

theorem land_two {s : State} (h : Vertical s) :
    (run s 2).pos.1 = (step s).pos.1 ∧
    (run s 2).pos.2 = if down (run s 2) then s.pos.2 - 1 else s.pos.2 + 1 := by
  have hh := land (s:=step s) (by simp [axis,show s.dir.horizontal = false from h])
  rw [mid h] at hh
  exact hh

theorem hit {s : State} {L Y : Int} (v : Bool) (hv : Vertical s)
    (hx : Within L s.pos.1) (hm : Within L (step s).pos.1) (hy : s.pos.2 = Y) :
    let h := refl L Y s
    fire (tile L Y h v s.board) (down s != v) (outer L s.pos.1) =
      some ⟨tile L Y h v (run s 2).board,!(down (run s 2) != v),outer L (run s 2).pos.1⟩ := by
  let h := refl L Y s
  let i := outer L s.pos.1
  let d := down s != v
  let c := dye h v (s.board (src L Y h i))
  let j := choose i d c
  have hs : s.pos = src L Y h i := src_eq hv hx hy
  have mf : Within L (move (src L Y h i) (turn (s.board (src L Y h i)) s.dir)).1 := by
    change Within L (move s.pos (turn (s.board s.pos) s.dir)).1 at hm
    rw [hs] at hm
    exact hm
  obtain ⟨hg,hdir,hpos⟩ := first L Y h v i (s.board (src L Y h i)) s.dir hv mf
  have hd : (step s).dir = depart h i j := by
    change turn (s.board s.pos) s.dir = _
    rw [hs]
    exact hdir
  have hp : (step s).pos = dst L Y h j := by
    change move s.pos (turn (s.board s.pos) s.dir) = _
    rw [hs]
    exact hpos
  have hf : (step s).board = flip s.board (src L Y h i) := congrArg (flip s.board) hs
  have hu : (run s 2).dir = turn (s.board (dst L Y h j)) (depart h i j) := by
    change turn ((step s).board (step s).pos) (step s).dir = _
    rw [hf,hp,hd,flip_other _ (distinct L Y h i j)]
  have hk : (run s 2).board = flip (flip s.board (src L Y h i)) (dst L Y h j) := by
    change flip (step s).board (step s).pos = _
    rw [hf,hp]
  have hj : (i && j) = false := by
    change (i && choose i d c) = false
    exact (show ∀ x y z : Bool, (x && choose x y z) = false by
      intro x y z; cases x <;> rfl) _ _ _
  dsimp only
  rw [(land_two hv).1,hp,dst_outer,hk]
  have hz : (!(down (run s 2) != v)) =
      if j then !dye h v (s.board (dst L Y h j)) else dye h v (s.board (dst L Y h j)) != i := by
    unfold down
    rw [hu]
    exact second h v i j _ hj
  rw [hz]
  exact fire_cell L Y h v i d s.board hg

def level (Y : Int) (v : Bool) (y : Int) := if v then Y-y else y-Y

def project (L Y : Int) (v : Bool) (s : State) : View :=
  ⟨level Y v s.pos.2,down s != v,outer L s.pos.1,tile L Y (refl L Y s) v s.board⟩

theorem project_next {s : State} {L : Int} (Y : Int) (v : Bool) (hv : Vertical s)
    (hx : Within L s.pos.1) (hm : Within L (step s).pos.1) :
    Next (project L Y v s) (project L Y v (run s 2)) := by
  have hr : refl L Y (run s 2) = refl L Y s := by simp only [refl,axisParity_run]
  have he : level Y v s.pos.2 = 0 ↔ s.pos.2 = Y := by
    cases v <;> simp [level] <;> omega
  unfold Next
  simp only [project,hr,he]
  refine ⟨?_,?_,hit v hv hx hm⟩
  · rw [(land_two hv).2]
    cases v <;> cases down (run s 2) <;> simp [level] <;> omega
  · intro h
    have hy : s.pos.2 ≠ Y := fun e => h (he.mpr e)
    exact tile_same (p:=s.pos) (q:=(step s).pos) hy (by rwa [mid hv]) _ _ _ _

end LangtonsAnt.Loom
