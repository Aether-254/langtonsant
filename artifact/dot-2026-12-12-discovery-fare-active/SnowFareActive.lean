import SnowFare

/-!
# Same-intercept equivalence with exact active ink

The finite law controls every experiment on an infinite board
at the same numerical coefficients and intercept. Cost is just
the number of distinct initially black sites actually queried,
including at arbitrary non-simple prefixes.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Fare
open Survey
variable {p q a C : Nat}

def trim (s : State) (N : Nat) : FiniteState := ⟨arrivals s s.board N,s.pos,s.dir⟩

theorem trim_marks (s : State) (N : Nat) :
    (trim s N).black.Nodup ∧
      ∀ p, (p∈(trim s N).black ↔ Seen s N p ∧ s.board p=true) :=
  ⟨Survey.unique s s.board N,fun _ => arrivals_iff⟩

theorem trim_length (s : State) (N : Nat) :
    (trim s N).black.length+white s N=reach s N := by
  unfold trim white reach
  change (arrivals s s.board N).length+_ = _
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Survey.advance,Survey.advance,Survey.advance]
    cases Survey.fresh s N <;> cases s.board (run s N).pos <;> simp <;> omega

theorem trim_same (s : State) (N : Nat) : Same s (trim s N).toState N := by
  apply (same_iff (s:=s) (t:=(trim s N).toState) ⟨rfl,rfl⟩).mpr
  intro i hi
  have he : Seen s N (run s i).pos := ⟨i,hi,rfl⟩
  change s.board (run s i).pos=decide ((run s i).pos∈arrivals s s.board N)
  cases hc : s.board (run s i).pos with
  | false =>
    apply Eq.symm
    apply decide_eq_false
    intro h
    have := (arrivals_iff.mp h).2
    rw [hc] at this
    contradiction
  | true => exact (decide_eq_true (arrivals_iff.mpr ⟨he,hc⟩)).symm

theorem trim_pose (s : State) (N : Nat) (i : Nat) (hi : i≤N) :
    Footprint.Match (run s i) (run (trim s N).toState i) := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    have hp := ih (by omega)
    have he := trim_same s N i (by omega)
    unfold readColor at he
    rw [←hp.1] at he
    exact Footprint.advance hp he

theorem trim_site (s : State) (N : Nat) {p : Point} (hp : Seen s N p)
    {i : Nat} (hi : i≤N) :
    (run s i).board p=(run (trim s N).toState i).board p := by
  apply (Footprint.agree (n:=i) (fun j hj => trim_pose s N j (by omega)) p).mpr
  obtain ⟨k,hk,rfl⟩ := hp
  exact (same_iff (s:=s) (t:=(trim s N).toState) ⟨rfl,rfl⟩).mp (trim_same s N) k hk

theorem trim_duplicate (s : State) (N : Nat) {i j : Nat} (hi : i≤N) (hj : j≤N) :
    (run s i).pos=(run s j).pos ↔
    (run (trim s N).toState i).pos=(run (trim s N).toState j).pos := by
  rw [(trim_pose s N i hi).1,(trim_pose s N j hj).1]

theorem trim_fresh (s : State) (N : Nat) {i : Nat} (hi : i≤N) :
    Survey.fresh s i=Survey.fresh (trim s N).toState i := by
  have hh : Survey.fresh s i=true ↔ Survey.fresh (trim s N).toState i=true := by
    rw [fresh_iff,fresh_iff]
    exact ⟨fun h k hk e => h k hk ((trim_duplicate s N (by omega : k≤N) hi).mpr e),
      fun h k hk e => h k hk ((trim_duplicate s N (by omega : k≤N) hi).mp e)⟩
  cases h : Survey.fresh s i <;> cases g : Survey.fresh (trim s N).toState i <;>
    simp [h,g] at hh ⊢

theorem trim_counts (s : State) (N : Nat) {i : Nat} (hi : i≤N) :
    reach s i=reach (trim s N).toState i ∧ white s i=white (trim s N).toState i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨hv,hw⟩ := ih (by omega)
    have hf := trim_fresh s N (by omega : i≤N)
    constructor
    · unfold reach at hv ⊢
      rw [Survey.advance,Survey.advance,hf,hv]
    · rw [white_step,white_step,hw,tick,tick,hf,trim_same s N i (by omega)]

theorem trim_volume (s : State) (N : Nat) : reach (trim s N).toState N=reach s N :=
  (trim_counts s N (Nat.le_refl _)).1.symm

theorem identical : Spiral.Price p q a C ↔ Active p q a C := by
  refine ⟨?_,Active.finite⟩
  intro h s N B hb
  have hh := h (trim s N) (trim_marks s N).1 N
  rw [trim_volume] at hh
  have hg := trim_length s N
  have := Nat.mul_le_mul_left a (show (trim s N).black.length≤B by omega)
  omega

theorem active_exact : Spiral.Price p q a C ↔
    ∀ s N, q*reach s N≤p*N+a*(reach s N-white s N)+C := by
  refine ⟨fun h s N => identical.mp h s N (reach s N-white s N) (by omega),?_⟩
  intro h
  apply identical.mpr
  intro s N B hb
  have := h s N
  have := Nat.mul_le_mul_left a (show reach s N-white s N≤B by omega)
  omega

#print axioms trim_marks
#print axioms trim_length
#print axioms trim_pose
#print axioms trim_site
#print axioms trim_duplicate
#print axioms trim_fresh
#print axioms trim_counts
#print axioms trim_same
#print axioms trim_volume
#print axioms identical
#print axioms active_exact
end LangtonsAnt.Oblique.Clock.Snow.Winding.Fare

/-!
# A small integer enlargement of the slope region

Mix the 5R estimate with 3V≤5R+8B+17 to cover the case
5u−p ∈ {1,2,3,4} as well, provided the mixing weights below
stay nonnegative. Here u=q−p.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Fare
open Survey

variable {p q a V R B u t l : Nat}

theorem mix (hs : (V-2*B-5*R+1)*(V-2*B-5*R+1)≤12*B+59)
    (hc : 3*V≤5*R+8*B+17) (hl : l+3*t=10*u)
    (ht : t≤4) (hu : 5*u≤p+t) :
    u*V≤p*R+(2*u+1)*B+(3*(l*l)+72)/10 := by
  have hx := absorb (X:=V-2*B-5*R) l hs
  have h₁ := Nat.mul_le_mul_left l (show V≤2*B+5*R+(V-2*B-5*R) by omega)
  rw [Nat.mul_add,Nat.mul_add l (2*B),Nat.mul_left_comm l 2 B,
    Nat.mul_left_comm l 5 R] at h₁
  have h₂ := Nat.mul_le_mul_left t hc
  rw [Nat.mul_add,Nat.mul_add t (5*R),Nat.mul_left_comm t 3 V,
    Nat.mul_left_comm t 5 R,Nat.mul_left_comm t 8 B,Nat.mul_comm t 17] at h₂
  have he (x : Nat) : l*x+3*(t*x)=10*(u*x) := by
    have hh := congrArg (fun y => y*x) hl
    change (l+3*t)*x=10*u*x at hh
    rwa [Nat.add_mul,Nat.mul_assoc 3,Nat.mul_assoc 10] at hh
  have := he V
  have := he R
  have := he B
  have hb := Nat.mul_le_mul_right B ht
  have hr := Nat.mul_le_mul_right R hu
  rw [Nat.mul_assoc 5,Nat.add_mul] at hr
  rw [Nat.succ_mul,Nat.mul_assoc 2]
  omega

theorem mixed (hp : 5*(q-p)≤3*p) (hs : 5*(q-p)≤p+4) (ha : 2*(q-p)<a) :
    ∃ C, Active p q a C := by
  let u := q-p
  let t := 5*u-p
  let l := 10*u-3*t
  refine ⟨(3*(l*l)+72)/10,?_⟩
  intro s N B hb
  let V := reach s N
  let R := N-V
  have hz : 3*V≤5*R+8*B+17 := by
    have := ceiling checked s N
    unfold R V
    omega
  have hl : l+3*t=10*u := by unfold l t u;omega
  have ht : t≤4 := by unfold t u;omega
  have hh := mix (V:=V) (R:=R) (B:=B) (active s N B hb) hz hl ht (by unfold t;omega : 5*u≤p+t)
  have hq := Nat.mul_le_mul_right V (show q≤p+u by unfold u;omega)
  have hi := Nat.mul_le_mul_right B (show 2*u+1≤a from ha)
  have hn : p*N=p*V+p*R := by
    rw [←Nat.mul_add,show V+R=N by unfold R V;have := size s N;omega]
  rw [Nat.add_mul] at hq
  change q*V≤p*N+a*B+_
  omega

theorem mixed_iff (hp : 5*(q-p)≤3*p) (hs : 5*(q-p)≤p+4) :
    (∃ C, Spiral.Price p q a C) ↔ q≤p ∨ 2*(q-p)<a := by
  refine ⟨fun ⟨_,h⟩ => necessary h,?_⟩
  rintro (h|h)
  · exact ⟨0,(free h).finite⟩
  obtain ⟨C,hc⟩ := mixed hp hs h
  exact ⟨C,hc.finite⟩

#print axioms mix
#print axioms mixed
#print axioms mixed_iff
end LangtonsAnt.Oblique.Clock.Snow.Winding.Fare
