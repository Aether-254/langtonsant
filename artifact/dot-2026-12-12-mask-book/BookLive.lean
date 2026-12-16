import BookFirst

/-!
# Two posts entering one physical copy, and coverage of the original suffix
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book

def Reached (b : Book) (s : State) (T : Nat) (m : List Bool) :=
  let p := half m.length
  ∃ r k i, (r,k)∈b.stock m ∧ i+k≤b.card m ∧
    Aligned s (chosen m r) (first T (anchor m) p i)

variable {s : State} {v : View} {T : Nat} {m : List Bool}

theorem Reached.unyaw {b : Book} (h : b.Reached (rotateState .east s) T m) :
    b.Reached s T m := by
  obtain ⟨r,k,i,hr,hi,ha⟩ := h
  refine ⟨r,k,i,hr,hi,fun n => ?_⟩
  exact (rotate_readColor .east s _).symm.trans (ha n)

variable (b : Book)

theorem collision (hh : Pattern v T m) (hl : v.Legit) (hq : 0<m.length)
    (hx : let p := half m.length; Rail (run v.s (launch (T+anchor m) p)) p (fee m)) :
    let p := half m.length
    ∃ i j z, 0<j ∧ i+j≤b.card m ∧ z<b.card m ∧
      Copy (run v.s (first T (anchor m) p i)) (chosen m (b.decode m z)) ∧
      Matches (chosen m (b.decode m z)) p (fee m) j := by
  let p := half m.length
  let q (i : Nat) := run v.s (first T (anchor m) p i)
  have hc (i : Nat) : ∃ z<b.card m, Copy (q i) (chosen m (b.decode m z)) := by
    apply b.represent (i:=i) hh hl hq
    unfold first
    rw [run_add]
    exact hx.after i
  let f := fun i => (hc i).choose
  have hs (i : Nat) : f i<b.card m ∧ Copy (q i) (chosen m (b.decode m (f i))) :=
    (hc i).choose_spec
  obtain ⟨i,j,hij,hj,he⟩ := Corner.Tip.repeat_index (fun i _ => (hs i).1)
  refine ⟨i,j-i,f i,by omega,by omega,(hs i).1,(hs i).2,fun n _ => ?_⟩
  have hj' := (hs j).2
  rw [←he] at hj'
  have hq' : q j=run (q i) (tick p (j-i)) := by
    unfold q first
    rw [←run_add,Nat.add_assoc,pair_tick p (Nat.le_of_lt hij)]
  have ha := hj'.color n
  rw [hq',read_at,Nat.add_comm] at ha
  exact ha.symm.trans ((hs i).2.color _)

theorem tight_east (hh : Pattern v T m) (hl : v.Legit) (hq : 0<m.length)
    (he : v.facing (T+anchor m+tick (half m.length) (half m.length))=.east) :
    b.Reached v.s T m := by
  let p := half m.length
  let d := anchor m
  let a := fee m
  have ho : Occurs m := ⟨hq,v,T,hl,hh⟩
  obtain ⟨_,ha,hf⟩ := anchor_data ho.mark
  have hx := rails hh hl hq ha he
  rw [hf] at hx
  obtain ⟨i,j,z,hj,hi,hz,hc,hjm⟩ := b.collision hh hl hq hx
  let U := first T d p i
  have hy : Rail (run v.s U) p a := by
    unfold U first
    rw [run_add]
    exact hx.after i
  let r := b.decode m z
  have hb : r<limit p a := b.valid _ _ hz
  have hm := keep_rail hc hy
  have hu : U=T+(d+1)+tick p (p+i) := by
    rw [tick_add];unfold U first launch;omega
  have hsiz : b.card m≤limit p a := b.bounded m
  have hclean : Clean m p a d r := by
    refine ⟨⟨j,hj,by omega,hjm⟩,?_⟩
    intro k hk hs
    have hp := rail_pass hm hk hs
    exact ⟨hp,visible_copy hh hl hq hu hc hp.positive hp.sound.1⟩
  obtain ⟨k,hk⟩ := clean_success hclean
  have hs := first_le (attempt_iff.mp hk).1 hj hjm
  have hpool : (r,k)∈pool m := pool_iff.mpr ⟨ho.mark,price ho 0,price ho 1,hb,hk⟩
  refine ⟨r,k,i,stock_iff.mpr ⟨hpool,z,hz,rfl⟩,?_,fun n => ?_⟩
  · omega
  rw [←read_at]
  exact hc.color n

theorem tight_cover (hh : Pattern v T m) (hl : v.Legit) (hq : 0<m.length) :
    b.Reached v.s T m := by
  cases he : v.facing (T+anchor m+tick (half m.length) (half m.length)) with
  | east => exact b.tight_east hh hl hq he
  | north =>
    exact (b.tight_east hh.yaw (v.yaw_legit hl) hq (by rw [View.yaw_facing,he];rfl)).unyaw
  | west =>
    exact (b.tight_east hh.yaw.yaw (v.yaw.yaw_legit (v.yaw_legit hl)) hq
      (by rw [View.yaw_facing,View.yaw_facing,he];rfl)).unyaw.unyaw
  | south =>
    exact (b.tight_east hh.yaw.yaw.yaw (v.yaw.yaw.yaw_legit (v.yaw.yaw_legit (v.yaw_legit hl))) hq
      (by rw [View.yaw_facing,View.yaw_facing,View.yaw_facing,he];rfl)).unyaw.unyaw.unyaw

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.Reached.unyaw
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.collision
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.tight_east
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.tight_cover
