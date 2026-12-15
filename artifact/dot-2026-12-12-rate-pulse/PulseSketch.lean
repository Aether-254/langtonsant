import PulseRate

/-!
# From a critical train to a blank-corner sketch

Use the state just after the first eastward record. Its column is
initially white; below the existing southern bound the board is also
white. Poses are constrained for 105 further steps. There is no premise
on the remaining northwest background.
-/
namespace LangtonsAnt.FinitePassage.Pulse
open Span

structure Sketch (s : State) (X Y : Int) : Prop where
  east : s.dir=.east
  blank : ∀ p : Point, X≤p.1 ∨ p.2<Y → s.board p=false
  right : ∀ i≤105, (run s i).pos.1≤X+↑(i/42)
  bottom : ∀ i≤105, Y-↑((i+21)/42)≤(run s i).pos.2
  at_right : ∀ k : Nat, k≤2 → (run s (42*k)).pos.1=X+k
  at_bottom : ∀ k : Nat, k≤2 → (run s (42*k+21)).pos.2=Y-↑(k+1)

namespace View
variable {v : View} {t n : Nat}

theorem same_south (hw : v.wide t) (h : v.front t) (h' : v.front (t+42))
    (hd : v.facing t=.south) : v.facing (t+42)=.south := by
  have hh := v.yaw.yaw.yaw.same_facing (v.yaw.yaw.yaw_wide (v.yaw.yaw_wide (v.yaw_wide hw)))
    ((v.yaw.yaw.yaw_front _).mpr ((v.yaw.yaw_front _).mpr ((v.yaw_front _).mpr h)))
    ((v.yaw.yaw.yaw_front _).mpr ((v.yaw.yaw_front _).mpr ((v.yaw_front _).mpr h')))
    (by rw [yaw_facing,yaw_facing,yaw_facing,hd];rfl)
  rw [yaw_facing,yaw_facing,yaw_facing] at hh
  have aux (d : Direction) (hn : d.right.right.right=.east) : d=.south := by
    cases d <;> simp [Direction.right] at hn ⊢
  exact aux _ hh

theorem Train.directions (p : v.Train t 5) (hw : v.wide t)
    (hd : v.facing t=.east) (he : v.facing (t+21)=.south) (i : Nat) (hi : i≤5) :
    v.facing (t+21*i)=if i%2=0 then .east else .south := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h₀ : i=0
    · subst i;exact hd
    by_cases h₁ : i=1
    · subst i;exact he
    let k := i-2
    have hk : k<i := by unfold k;omega
    have hm : t+21*i=t+21*k+42 := by unfold k;omega
    have hf := ih k hk (by omega)
    have h := p.1 k (by omega)
    have h' := p.1 i hi
    have hs := v.wide_mono hw (show t≤t+21*k by omega)
    rw [hm] at h' ⊢
    rw [show i%2=k%2 by unfold k;omega]
    split at hf
    · next heq =>
      rw [ite_eq_left heq]
      exact v.same_facing hs h h' hf
    · next heq =>
      rw [ite_eq_right heq]
      exact same_south hs h h' hf

private theorem flat (v : View) {t i : Nat}
    (h : ∀ j<i, ¬v.front (t+j)) :
    v.hi (t+i)=v.hi t ∧ v.lo (t+i)=v.lo t := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨hh,hl⟩ := ih (fun j hj => h j (by omega))
    have hx : ¬v.crosses (t+i) := fun hs => h i (by omega) ((v.front_iff _).mpr (.inl hs))
    have hf := v.edge_step (t+i)
    unfold crosses at hx
    rw [Int.min_eq_left (by omega),Int.max_eq_left (by omega)] at hf
    rw [←Nat.add_assoc]
    omega

theorem Train.between (p : v.Train t n) (k i : Nat) (hk : k<n) (hi : i≤20) :
    v.hi (t+21*k+1+i)=v.hi (t+21*k+1) ∧
    v.yaw.lo (t+21*k+1+i)=v.yaw.lo (t+21*k+1) :=
  ⟨(flat v (t:=t+21*k+1) (i:=i) (fun j hj => p.2 k hk j (by omega))).1,
   (flat v.yaw (t:=t+21*k+1) (i:=i) (fun j hj => p.yaw.2 k hk j (by omega))).2⟩

theorem east_beat (hf : v.front t) (hd : v.facing t=.east) :
    v.hi (t+1)=v.hi t+1 ∧ v.yaw.lo (t+1)=v.yaw.lo t ∧
    v.x (t+1)=v.hi (t+1) := by
  obtain ⟨h₀,h₁,_⟩ := v.east_at hf hd
  have hx := v.yaw.x_motion t
  rw [yaw_facing,hd] at hx
  change v.yaw.x (t+1)=v.yaw.x t at hx
  have hm := (v.yaw.edge_step t).1
  rw [hx,Int.min_eq_left (v.yaw.head_in t).1] at hm
  exact ⟨h₁.trans h₀,hm,h₁.symm⟩

theorem south_beat (hf : v.front t) (hd : v.facing t=.south) :
    v.hi (t+1)=v.hi t ∧ v.yaw.lo (t+1)=v.yaw.lo t-1 ∧
    v.yaw.x (t+1)=v.yaw.lo (t+1) := by
  obtain ⟨h₀,h₁,_⟩ := v.yaw.west_at ((v.yaw_front _).mpr hf) (by rw [yaw_facing,hd];rfl)
  have hx := v.x_motion t
  rw [hd] at hx
  change v.x (t+1)=v.x t at hx
  have hm := (v.edge_step t).2
  rw [hx,Int.max_eq_left (v.head_in t).2] at hm
  exact ⟨hm,h₁.trans h₀,h₁.symm⟩

theorem Train.corner_edges (p : v.Train t 5) (hw : v.wide t)
    (hd : v.facing t=.east) (he : v.facing (t+21)=.south) (i : Nat) (hi : i≤5) :
    v.hi (t+21*i+1)=v.hi t+1+↑(i/2) ∧
    v.yaw.lo (t+21*i+1)=v.yaw.lo t-↑((i+1)/2) := by
  induction i with
  | zero =>
    obtain ⟨h1,h2,_⟩ := east_beat p.first hd
    simp only [Nat.mul_zero,Nat.add_zero];omega
  | succ i ih =>
    specialize ih (by omega)
    have hx := p.between i 20 (by omega) (by decide)
    rw [show t+21*i+1+20=t+21*(i+1) by omega] at hx
    have hf := p.1 (i+1) hi
    have hn := p.directions hw hd he (i+1) hi
    split at hn
    · have := east_beat hf hn;omega
    · have := south_beat hf hn;omega

end View
end LangtonsAnt.FinitePassage.Pulse

#print axioms LangtonsAnt.FinitePassage.Pulse.View.Train.directions
#print axioms LangtonsAnt.FinitePassage.Pulse.View.Train.corner_edges
