import TenDock

/-!
# Sound progress inside the concrete suffix
-/

namespace LangtonsAnt.AxialTen
open AxialNine (horizontal vertical)

variable {T : Table} {X B : Int} {s : State}
  {L C j f b x y c : Nat} {e : Bool}

theorem fly_step (h : T.Checked) (hc : c<1024) (hcol : Column X B L c s.board)
    (hright : T.Right X B L b s.board) (hset : C.testBit c)
    (hx : s.pos.1=X+L+x) (hy : s.pos.2=B+y) (hyt : y<10)
    (hd : s.dir=horizontal e) (hp : T.play L C j (f+1) b x y e) :
    T.Progress X B s := by
  obtain ⟨hxl,hxt⟩ := play_bounds hp
  let a := 10*(x-1)
  let u := b.testBit (a+y) == e
  have hpos : s.pos=(X+L+x,B+y) := Prod.ext hx hy
  have hcolor : s.board s.pos=b.testBit (a+y) := by
    rw [hpos]; exact hright x y hxl hxt hyt
  obtain ⟨hx',hy',hd'⟩ := first (u:=u) hd (by rw [hcolor])
  refine ⟨by omega,Or.inr ?_⟩
  intro hb'
  have hmb := hb' (by omega) (by omega)
  have hn : ¬ ((y=0 ∧ u=false) ∨ (y=9 ∧ u=true)) := by
    split at hy' <;> simp_all
    all_goals omega
  let m := if u then y+1 else y-1
  have hm : (step s).pos.2=B+m := by
    unfold m
    split at hy' <;> split <;> simp_all
    all_goals omega
  have hmt : m<10 := by omega
  have hx'' : (step s).pos.1=X+L+x := by omega
  have hpos' : (step s).pos=(X+L+x,B+m) := Prod.ext hx'' hm
  have hr1 := hright.toggle hpos hxl hyt
  have hr2 := hr1.toggle hpos' hxl hmt
  have hc1 := hcol.away (p:=s.pos) (by omega)
  have hc2 := hc1.away (p:=(step s).pos) (by omega)
  let b' := b ^^^ 2^(a+y)
  have hcolor' : (step s).board (step s).pos=b'.testBit (a+m) := by
    rw [hpos']; exact hr1 x m hxl hxt hmt
  let r := b'.testBit (a+m) != u
  obtain ⟨hxe,hye,hde⟩ := second (e:=r) hd' (by rw [hcolor'])
  rw [Table.play,ite_eq_right (by omega : ¬ (x=0 ∨ T.width≤L+x))] at hp
  dsimp only at hp
  rw [ite_eq_right hn] at hp
  apply activate h hc hc2 hr2 hset _ _ hmt hde hp
  · change (step (step s)).pos.1=X+L+((if r then x+1 else x-1:Nat):Int)
    split <;> simp_all <;> omega
  · omega

theorem Phase.progress (h : T.Checked) (hv : Phase T X B s)
    (hp : (X+B+1)%2=axisParity s) (hb : T.Band X B s) : T.Progress X B s := by
  cases hv with
  | dock hi hr hc hcol hright hloc =>
    rcases hloc with ⟨hx,hw⟩|⟨hx,e,hd,hv⟩
    · exact west_step h hi hr hc hcol hright hx hw
    · exact seam_step h hi hr hc hcol hright hx hd hv hp hb
  | fly hc hcol hright hset hx hy hyt hd hplay =>
    exact fly_step h hc hcol hright hset hx hy hyt hd hplay

end LangtonsAnt.AxialTen
