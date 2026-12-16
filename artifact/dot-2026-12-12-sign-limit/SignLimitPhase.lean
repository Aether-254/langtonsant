import SignLimitTest

/-!
# Phase selection and the exact return pattern of a limit

No phase label refers to a particular absolute position. The residue
belongs to the starting times in the original orbit, not to the
heading or the pose used to realize the limit word.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit
open Bilateral Bilateral.Active Bilateral.Active.Focus Bilateral.Active.Compact

variable {s z : State} {P T N d n t a k : Nat} {S : Nat → Prop}

def Phase (s : State) (P r : Nat) (z : State) :=
  r<P ∧ Along s (fun t => t%P=r) z

theorem label (hp : 0<P) (hz : Cluster s z) : ∃ r, Phase s P r z := by
  let R := fun i j => ∀ a, a<j-i → readColor s (i+a)=readColor z a
  have hh : Unbounded R := by
    intro B
    obtain ⟨i,hi,_,he⟩ := hz (B+1) B
    exact ⟨i,i+(B+1),hi,by omega,fun a ha => he a (by omega)⟩
  obtain ⟨r,hr⟩ := pigeon hp (fun i _ => i) hh
  obtain ⟨i,_,_,_,_,rfl⟩ := hr 0
  refine ⟨i%P,Nat.mod_lt i hp,?_⟩
  intro n B
  obtain ⟨t,j,ht,hj,he,hm⟩ := hr (max n B)
  exact ⟨_,by omega,hm,fun a ha => he _ (by omega)⟩

theorem each (s : State) (h : t<P) : ∃ z, Phase s P t z := by
  obtain ⟨z,hz⟩ := extract s (show Frequent (fun i => i%P=t) from point h)
  exact ⟨z,h,hz⟩

theorem Phase.hit (hz : Phase s P t z) (hs : Stable s P) (a : Nat) (hd : 0<d) :
    Hit z a d ↔ Line s P ((t+a)%P) d := by
  obtain ⟨hr,hh⟩ := hz
  have hp : 0<P := by omega
  obtain ⟨V,hv⟩ := window_lines hs hp (d+1)
  obtain ⟨i,hi,hm,he⟩ := hh (a+d) V
  have hx := (observe he (Nat.le_refl (a+d))).symm.trans
    (hv (i+a) d (by omega) hd (by omega))
  rwa [Nat.add_mod_eq_add_mod_right a (hm.trans (Nat.mod_eq_of_lt hr).symm)] at hx

theorem Phase.rotate (hz : Phase s P t z) (a : Nat) :
    Phase s P ((t+a)%P) (run z a) := by
  obtain ⟨hr,hh⟩ := hz
  refine ⟨Nat.mod_lt _ (by omega),?_⟩
  intro N B
  obtain ⟨i,hi,hm,he⟩ := hh (a+N) B
  refine ⟨i+a,by omega,Nat.add_mod_eq_add_mod_right _
    (hm.trans (Nat.mod_eq_of_lt hr).symm),?_⟩
  intro k hk
  rw [Nat.add_assoc,he _ (by omega),readColor,readColor,run_add]

theorem Phase.same {u : State} (hz : Phase s P t z) (hu : Phase s P t u)
    (hs : Stable s P) : Equal z u 0 0 := by
  apply triangular.mpr
  intro a d
  cases d with
  | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ d => exact (hz.hit hs _ (by omega)).trans (hu.hit hs _ (by omega)).symm

end LangtonsAnt.SignTrace.Grid.Local.Limit
