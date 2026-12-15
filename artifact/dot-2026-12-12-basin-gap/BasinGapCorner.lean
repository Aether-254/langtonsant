import BasinGapReserve

/-!
# The two incident legs of a noninitial query

At a repeated site, both visits have the same entrance axis. Each
has one horizontal and one vertical neighbor in the opposite parity.
If both neighbors are fixed over all visits, so is the read, and
the site cannot repeat.
-/
namespace LangtonsAnt.Basin.Gap

def across (s : State) (i : Nat) := if axis s i then i-1 else i+1

def along (s : State) (i : Nat) := if axis s i then i+1 else i-1

def side (X Y : Int) : Prop := Y=X-1 ∨ Y=X+1

variable {s : State} {i j : Nat} {p : Point}

theorem neighbors (s : State) (hi : 0<i) :
    axis s (across s i)=(!axis s i) ∧ axis s (along s i)=(!axis s i) ∧
    side (run s i).pos.1 (run s (across s i)).pos.1 ∧
    (run s (across s i)).pos.2=(run s i).pos.2 ∧
    (run s (along s i)).pos.1=(run s i).pos.1 := by
  obtain ⟨t,rfl⟩ : ∃ t,i=t+1 := ⟨i-1,by omega⟩
  have hh : axis s t=(!axis s (t+1)) := by rw [alternate,Bool.not_not]
  have hh' : axis s (t+1+1)=(!axis s (t+1)) := alternate _ _
  have hp : (run s (t+1)).pos=move (run s t).pos (run s (t+1)).dir := rfl
  have hq : (run s (t+1+1)).pos=move (run s (t+1)).pos
      (turn ((run s (t+1)).board (run s (t+1)).pos) (run s (t+1)).dir) := rfl
  refine ⟨by unfold across;split <;> assumption,by unfold along;split <;> assumption,?_⟩
  unfold across along side axis
  rw [Nat.add_sub_cancel]
  cases hd : (run s (t+1)).dir <;> cases hc : (run s (t+1)).board (run s (t+1)).pos <;>
    simp only [hq,hc,hd,Direction.horizontal,turn,Direction.left,Direction.right,
      Bool.false_eq_true,ite_false,ite_true,move] at hp ⊢ <;> rw [hp] <;> simp <;> omega

theorem fixed_move {q : Point} {d e : Direction} (h : move q d=move q e) : d=e := by
  cases d <;> cases e <;> first | rfl | simp only [move,Prod.mk.injEq] at h;omega

theorem fixed_turn {a b : Bool} {d : Direction} (h : turn a d=turn b d) : a=b := by
  cases a <;> cases b <;> cases d <;> first | rfl | contradiction

theorem came (s : State) (hi : 0<i) :
    (run s i).pos=move (run s (i-1)).pos (run s i).dir := by
  obtain ⟨t,rfl⟩ : ∃ t,i=t+1 := ⟨i-1,by omega⟩
  rfl

theorem same_read (hi : 0<i) (hj : 0<j)
    (he : (run s i).pos=(run s j).pos)
    (ha : (run s (across s i)).pos=(run s (across s j)).pos)
    (hb : (run s (along s i)).pos=(run s (along s j)).pos) :
    readColor s i=readColor s j := by
  obtain ⟨hu,hv⟩ : (run s (i-1)).pos=(run s (j-1)).pos ∧
      (run s (i+1)).pos=(run s (j+1)).pos := by
    unfold across at ha
    unfold along at hb
    rw [axes he] at ha hb
    cases hz : axis s j <;> simp [hz] at ha hb <;> exact ⟨by assumption,by assumption⟩
  have hd : (run s i).dir=(run s j).dir := by
    have hx := he
    rw [came _ hi,came _ hj,hu] at hx
    exact fixed_move hx
  change move (run s i).pos (turn (readColor s i) (run s i).dir)=
    move (run s j).pos (turn (readColor s j) (run s j).dir) at hv
  rw [he,hd] at hv
  exact fixed_turn (fixed_move hv)

theorem unique (hp : ∀ k, (run s k).pos=p → readColor s k=readColor s i)
    (hi : (run s i).pos=p) (hj : (run s j).pos=p) (hlt : i<j) : False := by
  have ht (n : Nat) (hn : i<n) : (run s n).board p=(!readColor s i) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases he : (run s n).pos=p
      · rw [←hp n he]
        change LangtonsAnt.flip (run s n).board (run s n).pos p=(!((run s n).board (run s n).pos))
        simp [LangtonsAnt.flip,he]
      · have hne : n≠i := by intro h;subst n;exact he hi
        rw [run_succ,step]
        exact (flip_other _ (Ne.symm he)).trans (ih (by omega))
  have hh := hp j hj
  rw [readColor,hj,ht j hlt] at hh
  cases h : readColor s i <;> rw [h] at hh <;> contradiction

end LangtonsAnt.Basin.Gap
