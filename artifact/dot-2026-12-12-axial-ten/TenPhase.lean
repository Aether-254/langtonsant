import TenGeometry

/-!
# Docked and moving configurations

Docked configurations lie at or to the left of a table seam. Moving
ones lie strictly to its right, carry a checked suffix replay with
positive fuel and retain the actual color witness for the seam.
A zero-fuel replay must be converted back to a docked configuration.
-/

namespace LangtonsAnt.AxialTen
open AxialNine (horizontal vertical)

inductive Phase (T : Table) (X B : Int) (s : State) : Prop where
  | dock {i c : Nat} {R : Row} (hi : i<T.count) (hR : T.row i=R)
      (hc : c<1024) (hcol : Column X B R.seam c s.board)
      (hright : T.Right X B R.seam R.right s.board)
      (hloc : (s.pos.1<X+R.seam ∧ R.west.testBit c) ∨
        (s.pos.1=X+R.seam ∧ ∃ e, s.dir=horizontal e ∧
          (R.source (s.pos.2-B).toNat e).testBit c))
  | fly {L C j f b x y c : Nat} {e : Bool}
      (hc : c<1024) (hcol : Column X B L c s.board)
      (hright : T.Right X B L b s.board) (hset : C.testBit c)
      (hx : s.pos.1=X+L+x) (hy : s.pos.2=B+y) (hyt : y<10)
      (hd : s.dir=horizontal e)
      (hp : T.play L C j (f+1) b x y e)

variable {T : Table} {X B : Int} {s : State} {L C j f b x y c : Nat} {e : Bool}

theorem activate (h : T.Checked) (hc : c<1024) (hcol : Column X B L c s.board)
    (hright : T.Right X B L b s.board) (hset : C.testBit c)
    (hx : s.pos.1=X+L+x) (hy : s.pos.2=B+y) (hyt : y<10)
    (hd : s.dir=horizontal e) (hp : T.play L C j f b x y e) : Phase T X B s := by
  cases f with
  | succ f => exact .fly hc hcol hright hset hx hy hyt hd hp
  | zero =>
    rw [Table.play] at hp
    simp only [Table.land, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hj,hx'⟩,hland⟩ := hp
    have ht := h.seam_lt hj
    have he : (s.pos.2-B).toNat = y := by omega
    by_cases hs : (T.row j).seam=L
    · rw [ite_eq_left hs, Bool.and_eq_true, beq_iff_eq] at hland
      apply Phase.dock hj rfl hc
      · rw [hs]; exact hcol
      · rw [hs,←hland.1]; exact hright
      · right
        refine ⟨by omega,e,hd,?_⟩
        rw [he]
        exact inside_mem hland.2 hset
    · rw [ite_eq_right hs] at hland
      have hl : L<(T.row j).seam := by omega
      obtain ⟨hc',hr'⟩ := hright.project hl ht
      simp only [Bool.and_eq_true,beq_iff_eq] at hland
      apply Phase.dock hj rfl (Nat.mod_lt _ (by decide : 0<1024)) hc'
      · rw [←hland.1]; exact hr'
      · by_cases hleft : L+x<(T.row j).seam
        · left
          refine ⟨by omega,?_⟩
          simpa only [ite_eq_left hleft] using hland.2
        · right
          refine ⟨by omega,e,hd,?_⟩
          rw [he]
          simpa only [ite_eq_right hleft] using hland.2

theorem play_bounds (hp : T.play L C j (f+1) b x y e) : 0<x ∧ L+x<T.width := by
  rw [Table.play] at hp
  by_cases hx : x=0 ∨ T.width≤L+x
  · rw [ite_eq_left hx] at hp
    contradiction
  omega

theorem Phase.bound (h : T.Checked) (hv : Phase T X B s) : s.pos.1<X+T.width := by
  cases hv with
  | dock hi hr _ _ _ hloc =>
    have ht := h.seam_lt hi
    rw [hr] at ht
    rcases hloc with ⟨hx,_⟩|⟨hx,_⟩ <;> omega
  | fly _ _ _ _ hx _ _ _ hp =>
    have := play_bounds hp
    omega

theorem begin_phase (h : T.Checked) (hw : s.pos.1<X)
    (hz : ∀ p : Point, X≤p.1 → p.1<X+T.width → B≤p.2 → p.2<B+10 →
      s.board p=false) : Phase T X B s := by
  have hs := h.1
  simp only [Table.start, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  obtain ⟨⟨hn,hzero⟩,hc⟩ := hs
  have hl := h.seam_lt hn
  apply Phase.dock hn rfl (by decide : 0<1024)
  · intro j hj
    simp only [Nat.zero_testBit]
    exact hz _ (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)
  · rw [hzero]
    intro i j hi ht hj
    simp only [Nat.zero_testBit]
    exact hz _ (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)
  · exact Or.inl ⟨by omega,hc⟩

end LangtonsAnt.AxialTen
