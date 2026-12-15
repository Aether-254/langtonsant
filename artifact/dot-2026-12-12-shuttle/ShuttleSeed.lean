import ShuttleWave

/-!
# An infinite-background recurrent walk

The background is zero outside five columns and eventually two-row
periodic in each vertical direction. The ant revisits (2,0), heading
north, at every time 8n² + 48n. The board is not asserted to repeat.
-/
namespace LangtonsAnt.Shuttle

def index (x : Int) : Port := ⟨x.toNat%5,Nat.mod_lt _ (by decide)⟩

theorem index_val (i : Port) : index (i.val:Int) = i := by
  apply Fin.ext
  simp [index,Nat.mod_eq_of_lt i.isLt]

def paint (lo hi : Ray) : Board := fun p =>
  if 0 ≤ p.1 ∧ p.1 ≤ 4 then
    if 0 ≤ p.2 then hi p.2.toNat (index p.1)
    else lo (-1-p.2).toNat (index p.1)
  else false

def seed : State :=
  ⟨paint (invert (mask 4 ▻ stack 0)) (stack 0),(2,0),.north⟩

theorem initial : Balanced 0 seed := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro k i
    have hx : 0 ≤ (i.val:Int) ∧ (i.val:Int) ≤ 4 := by omega
    have hk : ¬ (k:Int) ≤ -1 := by omega
    have he : (-1-(-1-(k:Int))).toNat=k := by omega
    simp [seed,paint,cell,height,hx,hk,he,index_val]
  · intro k i
    have hx : 0 ≤ (i.val:Int) ∧ (i.val:Int) ≤ 4 := by omega
    simp [seed,paint,cell,height,hx,index_val]

theorem seed_outside (p : Point) (h : p.1<0 ∨ 4<p.1) : seed.board p=false := by
  have hx : ¬(0≤p.1 ∧ p.1≤4) := by omega
  simp [seed,paint,hx]

theorem tail_mark (n : Nat) : seed.board (3,((2*n+3:Nat):Int)) = true := by
  have h := initial.above (2*n+3) (3:Port)
  have hm : stack 0 (2*n+3) (3:Port) = true := by
    change mask (if (2*n)%2=0 then 9 else 23) (3:Port)=true
    rw [ite_eq_left (by omega)]
    rfl
  rw [hm] at h
  change seed.board (3,0+((2*n+3:Nat):Int)) = true at h
  rwa [Int.zero_add] at h

theorem seed_infinite : ¬ FiniteSupport seed.board := by
  rintro ⟨xs,hs⟩
  have upper : ∀ l : List Point, ∃ K : Nat, ∀ p ∈ l, p.2 < (K:Int) := by
    intro l
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨K,hK⟩ := ih
      refine ⟨K+a.2.toNat+1,?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl|h
      · omega
      · have := hK p h
        omega
  obtain ⟨K,hK⟩ := upper xs
  have ht := hK _ (hs _ (tail_mark K))
  change ((2*K+3:Nat):Int) < K at ht
  omega

theorem Balanced.head {n : Nat} {s : State} (h : Balanced n s) :
    s.pos=(2,0) ∧ s.dir=.north := ⟨h.pos,h.dir⟩

theorem checkpoints (n : Nat) : ∃ t, Walk seed t (epoch n) ∧ Balanced n t := by
  induction n with
  | zero =>
    refine ⟨seed,⟨rfl,?_⟩,initial⟩
    intro k hk
    change k ≤ 0 at hk
    rw [show k=0 by omega]
    change (0:Int) ≤ 2 ∧ 2 ≤ (4:Int)
    decide
  | succ n ih =>
    obtain ⟨s,hw,hb⟩ := ih
    obtain ⟨t,hw',hb'⟩ := lap hb
    rw [epoch_succ]
    exact ⟨t,hw.join hw',hb'⟩

theorem returns (n : Nat) :
    (run seed (8*n*n+48*n)).pos=(2,0) ∧ (run seed (8*n*n+48*n)).dir=.north := by
  obtain ⟨t,hw,hb⟩ := checkpoints n
  rw [show 8*n*n+48*n=epoch n by rfl,hw.1]
  exact hb.head

theorem five (k : Nat) : 0 ≤ (run seed k).pos.1 ∧ (run seed k).pos.1 ≤ 4 := by
  obtain ⟨_,hw,_⟩ := checkpoints k
  exact hw.2 _ (by unfold epoch;omega)

theorem recurrent : Recurrent (fun k => (run seed k).pos) (2,0) :=
  fun N => ⟨8*N*N+48*N,by omega,(returns N).1⟩

theorem example_five : ∃ s : State, ¬ FiniteSupport s.board ∧
    (∀ k, 0 ≤ (run s k).pos.1 ∧ (run s k).pos.1 ≤ 4) ∧
    Recurrent (fun k => (run s k).pos) (2,0) :=
  ⟨seed,seed_infinite,five,recurrent⟩

end LangtonsAnt.Shuttle
