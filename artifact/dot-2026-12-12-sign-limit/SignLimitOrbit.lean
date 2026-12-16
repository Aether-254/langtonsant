import SignLimitPhase

/-!
# A single cycle of limit metrics

Choose one read limit and one cofinal phase witnessing it. Every other
limit has the matrix of some shift of this one by less than P. The
same rotation aligns every fixed moving horizon far out in the source;
only the required initial waiting time can depend on the horizon.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit
open Bilateral Bilateral.Active Bilateral.Active.Focus Bilateral.Active.Compact

variable {s z : State} {P T N d n t a k : Nat} {S : Nat → Prop}

theorem delta {r : Nat} (hr : r<P) (ht : t<P) : ∃ a, a<P ∧ (r+a)%P=t := by
  by_cases he : r≤t
  · exact ⟨t-r,by omega,by rw [Nat.add_sub_cancel' he,Nat.mod_eq_of_lt ht]⟩
  exact ⟨t+P-r,by omega,by rw [show r+(t+P-r)=t+P by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt ht]⟩

theorem Phase.compare {r : Nat} {u : State} (hz : Phase s P r z) (hu : Phase s P t u)
    (hs : Stable s P) (he : (r+a)%P=t) : Equal u z 0 a := by
  apply triangular.mpr
  intro i d
  rw [Nat.zero_add]
  cases d with
  | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ d =>
    rw [hu.hit hs _ (by omega),hz.hit hs _ (by omega),←he,
      ←Nat.add_assoc,Nat.add_mod_eq_add_mod_right i (Nat.mod_mod _ _)]

theorem orbit (hs : Stable s P) (hp : 0<P) (hz : Cluster s z) {u : State}
    (hu : Cluster s u) : ∃ a, a<P ∧ Equal u z 0 a := by
  obtain ⟨r,hr⟩ := label hp hz
  obtain ⟨t,ht⟩ := label hp hu
  obtain ⟨a,ha,he⟩ := delta hr.1 ht.1
  exact ⟨a,ha,hr.compare ht hs he⟩

theorem Phase.track {r : Nat} (hz : Phase s P r z) (hs : Stable s P) (n : Nat) :
    ∃ B, ∀ t a, B≤t → t%P=(r+a)%P → Strip s z t a n := by
  have hr := hz.1
  obtain ⟨B,hb⟩ := window_lines hs (by omega) n
  refine ⟨B,?_⟩
  intro t a ht he
  apply window.mpr
  intro i d hd
  by_cases hz' : 0<d
  · rw [hb _ _ (by omega) hz' hd,hz.hit hs _ hz',←Nat.add_assoc,
      Nat.add_mod_eq_add_mod_right i he]
  rw [show d=0 by omega]
  exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem tracking (hs : Stable s P) (hp : 0<P) (hz : Cluster s z) :
    ∃ r, r<P ∧ ∀ n, ∃ B, ∀ t a, B≤t → t%P=(r+a)%P → Strip s z t a n := by
  obtain ⟨r,hr⟩ := label hp hz
  exact ⟨r,hr.1,hr.track hs⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit
