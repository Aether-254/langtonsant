import OddGaps

/-!
# Eastern and southern historical edges between arbitrary equally spaced marks.
-/
namespace LangtonsAnt.FinitePassage.Pulse.View

open Span

variable {v : View} {t n q : Nat}

theorem same_down (hw : v.Broad t q) (h : v.front t) (h' : v.front (t+2*q))
    (hd : v.facing t=.south) : v.facing (t+2*q)=.south := by
  have hh := v.yaw.yaw.yaw.same_east (v.yaw.yaw.yaw_broad (v.yaw.yaw_broad (v.yaw_broad hw)))
    ((v.yaw.yaw.yaw_front _).mpr ((v.yaw.yaw_front _).mpr ((v.yaw_front _).mpr h)))
    ((v.yaw.yaw.yaw_front _).mpr ((v.yaw.yaw_front _).mpr ((v.yaw_front _).mpr h')))
    (by rw [yaw_facing,yaw_facing,yaw_facing,hd];rfl)
  rw [yaw_facing,yaw_facing,yaw_facing] at hh
  have aux (d : Direction) (hn : d.right.right.right=.east) : d=.south := by
    cases d <;> simp [Direction.right] at hn ⊢
  exact aux _ hh

theorem Gaps.directions (p : v.Gaps t q 5) (hw : v.Broad t q)
    (hd : v.facing t=.east) (he : v.facing (t+q)=.south) (i : Nat) (hi : i≤5) :
    v.facing (t+q*i)=if i%2=0 then .east else .south := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h₀ : i=0
    · subst i;exact hd
    by_cases h₁ : i=1
    · subst i;rw [Nat.mul_one];exact he
    let k := i-2
    have hk : k<i := by unfold k;omega
    have hm : t+q*i=t+q*k+2*q := by
      rw [show i=k+2 by unfold k;omega,Nat.mul_add,Nat.mul_comm q 2];omega
    have hf := ih k hk (by omega)
    have h := p.1 k (by omega)
    have h' := p.1 i hi
    have hs := v.broad_mono hw (show t≤t+q*k by omega)
    rw [hm] at h' ⊢
    rw [show i%2=k%2 by unfold k;omega]
    split at hf
    · next heq =>
      rw [ite_eq_left heq]
      exact v.same_east hs h h' hf
    · next heq =>
      rw [ite_eq_right heq]
      exact same_down hs h h' hf

private theorem flat_gap (v : View) {t i : Nat}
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

theorem Gaps.between (p : v.Gaps t q n) (k i : Nat) (hk : k<n) (hi : i<q) :
    v.hi (t+q*k+1+i)=v.hi (t+q*k+1) ∧
    v.yaw.lo (t+q*k+1+i)=v.yaw.lo (t+q*k+1) :=
  ⟨(flat_gap v (t:=t+q*k+1) (i:=i) (fun j hj => p.2 k hk j (by omega))).1,
   (flat_gap v.yaw (t:=t+q*k+1) (i:=i) (fun j hj => p.yaw.2 k hk j (by omega))).2⟩

theorem Gaps.corner_edges (hq : 0<q) (p : v.Gaps t q 5) (hw : v.Broad t q)
    (hd : v.facing t=.east) (he : v.facing (t+q)=.south) (i : Nat) (hi : i≤5) :
    v.hi (t+q*i+1)=v.hi t+1+↑(i/2) ∧
    v.yaw.lo (t+q*i+1)=v.yaw.lo t-↑((i+1)/2) := by
  induction i with
  | zero =>
    obtain ⟨h1,h2,_⟩ := east_beat p.first hd
    simp only [Nat.mul_zero,Nat.add_zero];omega
  | succ i ih =>
    specialize ih (by omega)
    have hx := p.between i (q-1) (by omega) (by omega)
    rw [show t+q*i+1+(q-1)=t+q*(i+1) by rw [Nat.mul_succ];omega] at hx
    have hf := p.1 (i+1) hi
    have hn := p.directions hw hd he (i+1) hi
    split at hn
    · have := east_beat hf hn;omega
    · have := south_beat hf hn;omega

end LangtonsAnt.FinitePassage.Pulse.View

#print axioms LangtonsAnt.FinitePassage.Pulse.View.Gaps.directions
#print axioms LangtonsAnt.FinitePassage.Pulse.View.Gaps.between
#print axioms LangtonsAnt.FinitePassage.Pulse.View.Gaps.corner_edges
