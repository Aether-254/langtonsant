import RippleClasses

/-!
# Exact times of the first representatives in a translating period

The profile is a cyclic condition, and its origin can differ from
the origin of the physical or normalized read word. We record the
rotation explicitly instead of assuming both origins agree.
-/
namespace LangtonsAnt.Ripple.Fibre

def active (j : Nat) := decide (86+j%104 ∈ Garden.timetable)
def offset104 (U T : Nat) := (T+104-U%104)%104

variable {a : State} {U T P i : Nat} {v : Point}

theorem Profile.at_time (h : Profile a U) (hu : U≤i) :
    Fresh a i ↔ active (i-U)=true := by
  unfold active
  rw [decide_eq_true_eq]
  have hh := h ((i-U)/104) ((i-U)%104) (by omega)
  rw [show U+104*((i-U)/104)+(i-U)%104=i by omega] at hh
  exact hh

theorem Profile.at_rank (h : Profile a U) (hr : HighwayFrom a T P v)
    (hp : 0<P) (hi : i<P) : Drift.stableRank P (readColor (run a T)) i=0 ↔
      active (offset104 U T+i)=true := by
  obtain ⟨N,hN⟩ := first_seen a T
  let K := 2*P+U+N
  have hg : K≤P*K := Nat.le_mul_of_pos_left K hp
  have h₁ : 2*P≤K := by unfold K;omega
  have h₂ : N≤P*K+i := by unfold K at *;omega
  have h₃ : U≤T+(P*K+i) := by unfold K at *;omega
  have h₄ : 104∣P*K := Nat.dvd_mul_right_of_dvd (h.physical hr) K
  rw [←block_fresh (onset hr) hp h₁ hi,←hN _ h₂,h.at_time h₃]
  simp only [active,show (T+(P*K+i)-U)%104=(offset104 U T+i)%104 by
    unfold offset104;omega]

theorem Profile.representatives (h : Profile a U) (hr : HighwayFrom a T P v)
    (hp : 0<P) : rankZeroReps P (readColor (run a T)) =
      (List.range P).filter (fun i => active (offset104 U T+i)) := by
  apply List.filter_congr
  intro j hj
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact h.at_rank hr hp (List.mem_range.mp hj)

def sync (m b t : Nat) := decide (t%m=b) && active t

def share (m b : Nat) := ((List.range' 0 104).filter (sync m b)).length

theorem cycle_count (f : Nat → Bool) (hf : ∀ j, f (j+104)=f j) (s : Nat) :
    ((List.range' s 104).filter f).length=((List.range' 0 104).filter f).length := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h₁ := congrArg (fun xs => (xs.filter f).length)
      (List.range'_succ (s:=s) (step:=1) (n:=104))
    have h₂ := congrArg (fun xs => (xs.filter f).length)
      (List.range'_concat (s:=s) (step:=1) (n:=104))
    simp only [List.filter_cons,List.filter_append,List.length_append,List.filter_nil,
      Nat.one_mul,hf] at h₁ h₂
    cases hh : f s <;> simp [hh] at h₁ h₂ <;> omega

theorem repeated_count (f : Nat → Bool) (hf : ∀ j, f (j+104)=f j) (s k : Nat) :
    ((List.range' s (104*k)).filter f).length=
      ((List.range' 0 104).filter f).length*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←List.range'_append,List.filter_append,List.length_append,ih,
      cycle_count f hf (s+1*(104*k)),Nat.mul_succ]

theorem Profile.census (h : Profile a U) (hr : HighwayFrom a T P v) (hp : 0<P)
    {m : Nat} (hm : m∣104) (b : Nat) :
    ((rankZeroReps P (readColor (run a T))).filter
      (fun i => decide ((offset104 U T+i)%m=b))).length=share m b*(P/104) := by
  have hf (j : Nat) : sync m b (j+104)=sync m b j := by
    have hh : (j+104)%m=j%m := by
      obtain ⟨k,hk⟩ := hm
      rw [hk,Nat.add_mul_mod_self_left]
    simp only [sync,active,hh,Nat.add_mod_right]
  have hg := repeated_count (sync m b) hf (offset104 U T) (P/104)
  have hdiv := h.physical hr
  rw [show 104*(P/104)=P by omega,List.range'_eq_map_range,List.filter_map,List.length_map] at hg
  rw [h.representatives hr hp,List.filter_filter]
  exact hg

theorem parity_shares : share 2 0=12 ∧ share 2 1=10 := by decide +kernel

theorem quarter_shares :
    share 4 0=6 ∧ share 4 1=5 ∧ share 4 2=6 ∧ share 4 3=5 := by decide +kernel

end LangtonsAnt.Ripple.Fibre
