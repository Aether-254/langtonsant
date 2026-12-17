import SnowQuayTree

/-!
# Pointwise optimum and exact finite witnesses

Fix B marks, R repeats, and a time cap N. Set L=min(N,H(B,R)),
where H is the last feasible horizon. Every legal prefix has length
at most L and hence volume at most the unrestricted V(B,L).
Conversely, some seed reaches L on budget, so any seed maximizing
volume at L is still on budget. Thus maximizing the sum is enough:
it attains both coordinate bounds, independently of any tie-breaking.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Quay
open Survey Review Winding.Fare.Word Beacon Surf

variable {B R N L V H : Nat}

theorem fits_volume (hv : Wins B L V) : Fits B R L ↔ L≤V+R := by
  constructor
  · rintro ⟨f,hd,hb,hf⟩
    have := hv.2 f hd hb
    omega
  intro h
  obtain ⟨f,hd,hb,he⟩ := hv.1
  exact ⟨f,hd,hb,by omega⟩

theorem joint (hh : Last B R H) (hl : L=min N H) (hv : Wins B L V) :
    (top B R N).length=L ∧ volume (top B R N)=V := by
  have hf : Fits B R L := hh.classify.mpr (by omega)
  have hr : L≤V+R := (fits_volume hv).mp hf
  obtain ⟨g,_,hg,ht⟩ := hv.1
  have h₁ := experiment (f:=g) hg (R:=R) (n:=L) (by omega) (N:=N) (by omega)
  unfold value at h₁
  obtain ⟨hx,hk⟩ := bounds B R N
  obtain ⟨hd,hb,_,he,hr'⟩ := hx.realize
  let f := paint B (top B R N)
  have h₂ : (top B R N).length≤H := hh.2 _ ⟨f,hd,hb,hr'⟩
  have h₃ := hv.2 f hd hb
  have h₄ := Harbor.truncate f.toState L (top B R N).length
  change reach f.toState (top B R N).length=volume (top B R N) at he
  omega

def result (B R N : Nat) := paint B (top B R N)

theorem witness (B R N : Nat) :
    let f := result B R N
    let xs := top B R N
    f.black.Nodup ∧ f.black.length=B ∧ Shows f.toState xs ∧
    reach f.toState xs.length=volume xs ∧ xs.length≤reach f.toState xs.length+R :=
  (bounds B R N).1.realize

def maxVolume (B N : Nat) := volume (top B N N)
def maxTime (B R : Nat) := (top B R (Beacon.upper B R)).length

theorem forward (B N : Nat) :
    Wins B N (maxVolume B N) ∧ (top B N N).length=N ∧
      reach (result B N N).toState N=maxVolume B N := by
  obtain ⟨V,hv⟩ := best B N
  obtain ⟨H,hh⟩ := exists_last B N
  have ht : N≤H := hh.classify.mp ((fits_volume hv).mpr (by omega))
  obtain ⟨hl,he⟩ := joint hh (N:=N) (by omega) hv
  have hu := (witness B N N).2.2.2.1
  rw [hl] at hu
  exact ⟨by unfold maxVolume;rw [he];exact hv,hl,hu⟩

theorem inverse (B R : Nat) :
    Last B R (maxTime B R) ∧
      reach (result B R (Beacon.upper B R)).toState (maxTime B R)+R=maxTime B R ∧
      Survey.fresh (result B R (Beacon.upper B R)).toState (maxTime B R)=false := by
  obtain ⟨H,hh⟩ := exists_last B R
  have hl := (joint hh (N:=Beacon.upper B R)
    (Nat.min_eq_right hh.1.bound).symm hh.plateau.2.1).1
  have hm : Last B R (maxTime B R) := by unfold maxTime;rw [hl];exact hh
  obtain ⟨hd,hb,_,_,hr⟩ := witness B R (Beacon.upper B R)
  obtain ⟨he,_,hf⟩ := hm.forced (result B R (Beacon.upper B R)) hd hb hr
  exact ⟨hm,he,hf⟩

theorem volume_iff : Wins B N V ↔ maxVolume B N=V := by
  have hm := (forward B N).1
  refine ⟨?_,fun h => h ▸ hm⟩
  intro hv
  obtain ⟨f,hf,hb,he⟩ := hv.1
  obtain ⟨g,hg,hc,ht⟩ := hm.1
  have := hm.2 f hf hb
  have := hv.2 g hg hc
  omega

theorem time_iff : Last B R H ↔ maxTime B R=H := by
  have hm := (inverse B R).1
  exact ⟨fun h => hm.unique h,fun h => h ▸ hm⟩

theorem equivalent (B R N : Nat) :
    (Fits B R N ↔ N≤maxTime B R) ∧
    (N≤maxTime B R ↔ N≤maxVolume B N+R) :=
  ⟨(inverse B R).1.classify,
    (inverse B R).1.classify.symm.trans (fits_volume (forward B N).1)⟩

theorem all_fresh (B N : Nat) : maxVolume B N=N ↔ N≤maxTime B 0 := by
  have hh := (equivalent B 0 N).2
  obtain ⟨f,_,_,hf⟩ := (forward B N).1.1
  have := Winding.size f.toState N
  omega

#print axioms fits_volume
#print axioms joint
#print axioms witness
#print axioms forward
#print axioms inverse
#print axioms volume_iff
#print axioms time_iff
#print axioms equivalent
#print axioms all_fresh
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Quay

/-!
# Charging only the initial marks encountered before the cutoff

The board in the universal bounds may have infinite support.
In that setting B is only an upper bound on the number of
distinct initially black sites queried at times [0,n).
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Quay
open Survey Winding.Fare.Word Beacon Surf

variable {s : State} {n B R N V H B' R' N' : Nat}

theorem replay_active (hb : reach s n≤white s n+B) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      Same s f.toState n ∧ reach f.toState n=reach s n := by
  let xs := tape s n
  have hx := displays s n
  have hl : xs.length=n := by simp [xs,tape]
  have hv := counts hx
  change volume xs=reach s xs.length ∧ ink xs+white s xs.length=reach s xs.length at hv
  rw [hl] at hv
  have he : Legal B n xs := ⟨accepts hx,by omega,by omega⟩
  obtain ⟨hd,hm,hg,ht,_⟩ := he.realize
  rw [hl] at ht
  refine ⟨paint B xs,hd,hm,?_,ht.trans hv.1⟩
  intro i hi
  have hi' : i<xs.length := by omega
  exact Option.some.inj ((hx i hi').symm.trans (hg i hi'))

theorem active (hb : reach s n≤white s n+B)
    (hr : n≤reach s n+R) (hn : n≤N) :
    n≤(top B R N).length ∧ reach s n≤volume (top B R N) := by
  obtain ⟨f,hd,hf,_,ht⟩ := replay_active hb
  obtain ⟨H,hh⟩ := exists_last B R
  obtain ⟨V,hv⟩ := best B (min N H)
  obtain ⟨hl,he⟩ := joint hh rfl hv
  have hu := hh.2 n ⟨f,hd,hf,by omega⟩
  have h₁ := hv.2 f hd hf
  have h₂ := Harbor.truncate f.toState (min N H) n
  omega

theorem active_volume (B N V : Nat) :
    (∀ s, reach s N≤white s N+B → reach s N≤V) ↔ maxVolume B N≤V := by
  constructor
  · intro h
    obtain ⟨f,_,hb,he⟩ := (forward B N).1.1
    have ht := charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) N
    rw [hb] at ht
    rw [←he]
    exact h f.toState ht
  intro hm s hb
  exact Nat.le_trans (active hb (R:=N) (by omega) (Nat.le_refl N)).2 hm

theorem active_time (B R n : Nat) :
    (∃ s, reach s n≤white s n+B ∧ n≤reach s n+R) ↔ n≤maxTime B R := by
  rw [←(equivalent B R n).1]
  constructor
  · rintro ⟨s,hb,hr⟩
    obtain ⟨f,hd,hf,_,ht⟩ := replay_active hb
    exact ⟨f,hd,hf,by omega⟩
  rintro ⟨f,_,hb,hr⟩
  have ht := charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) n
  rw [hb] at ht
  exact ⟨f.toState,ht,hr⟩

theorem monotone (hb : B≤B') (hr : R≤R') (hn : N≤N') :
    (top B R N).length≤(top B' R' N').length ∧
    volume (top B R N)≤volume (top B' R' N') := by
  obtain ⟨_,hm,_,he,ht⟩ := witness B R N
  let f := result B R N
  have hc := charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h)
    (top B R N).length
  change f.black.length=B at hm
  rw [hm] at hc
  have hl := (bounds B R N).2
  have hh := active (B:=B') (R:=R') (N:=N') (s:=f.toState) (n:=(top B R N).length)
    (by omega) (Nat.le_trans ht (Nat.add_le_add (Nat.le_refl _) hr)) (by omega)
  rw [←he]
  exact hh

#print axioms replay_active
#print axioms active
#print axioms active_volume
#print axioms active_time
#print axioms monotone
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Quay
