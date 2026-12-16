import SnowRoster

/-!
# The short side of the 7/11 face

For 1 ≤ B ≤ 16 choose the earliest (n,V) at which a board with
exactly B marks can attain 11 V = 7 n + 10 B + 23. Times count
queries in [0,n); V is the number of distinct queried sites.

This file proves two closed half-plane bounds through the chosen
point, using just the previous face, integrality and V ≤ n.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Rise
open Survey Offsets

def index (B : Nat) := if B≤13 then min 5 ((B-1)/2) else 6
def time (B : Nat) := 8*B+3-11*index B
def count (B : Nat) := 6*B+4-7*index B

/-- Counts with one or three revisits at the chosen optimizer. -/
def Short (B : Nat) : Prop := B≤12 ∨ B=14
instance (B : Nat) : Decidable (Short B) := by unfold Short;infer_instance

def top (B : Nat) := if Short B then 2 else 9
def scale (B : Nat) := if Short B then 3 else 14

def Pool (B k : Nat) := k≤6 ∧ AllowedOffset B k
def Face (B n V : Nat) := ∃ k, Pool B k ∧ n+11*k=8*B+3 ∧ V+7*k=6*B+4

variable {B k n V : Nat}

structure Data (B : Nat) : Prop where
  member : Pool B (index B)
  latest : ∀ k, Pool B k → k≤index B
  clock : time B+11*index B=8*B+3
  volume : count B+7*index B=6*B+4
  plane : 11*count B=7*time B+10*B+23
  gap : count B+1≤time B ∧ time B≤count B+7
  small : Short B ↔ time B≤count B+3

theorem data (hb : 0<B) (ht : B≤16) : Data B := by
  constructor
  · unfold Pool AllowedOffset index
    split <;> omega
  · intro k h
    unfold Pool AllowedOffset at h
    unfold index
    split <;> omega
  · unfold time index
    split <;> omega
  · unfold count index
    split <;> omega
  · unfold time count index
    split <;> omega
  · unfold time count index
    split <;> omega
  · unfold Short time count index
    split <;> omega

theorem sample (hb : 0<B) (ht : B≤16) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      reach f.toState (time B)=count B := by
  have h := data hb ht
  obtain ⟨f,hd,hf,hm,_⟩ := (sixteen hb ht (n:=time B) (V:=count B)).mpr
    ⟨index B,h.member.1,h.member.2,h.clock,h.volume⟩
  exact ⟨f,hd,hf,hm⟩

theorem earliest (hb : 0<B) (ht : B≤16) (h : Face B n V) :
    time B≤n ∧ count B≤V := by
  obtain ⟨k,hk,hn,hv⟩ := h
  have d := data hb ht
  have := d.latest k hk
  have := d.clock
  have := d.volume
  omega

theorem face_iff (hb : 0<B) (ht : B≤16) (f : FiniteState)
    (hd : f.black.Nodup) (hf : f.black.length=B) (n : Nat) :
    11*reach f.toState n+7*time B=7*n+11*count B ↔ Face B n (reach f.toState n) := by
  have := (data hb ht).plane
  constructor
  · intro he
    obtain ⟨k,hk,ha,hn,hv⟩ := (sixteen hb ht (n:=n) (V:=reach f.toState n)).mp
      ⟨f,hd,hf,rfl,by omega⟩
    exact ⟨k,⟨hk,ha⟩,hn,hv⟩
  · rintro ⟨k,_,hn,hv⟩
    omega

theorem planes (hb : 0<B) (ht : B≤16) (f : FiniteState)
    (hd : f.black.Nodup) (hf : f.black.length=B) (n : Nat) :
    11*reach f.toState n+7*time B≤7*n+11*count B ∧
    scale B*reach f.toState n+top B*time B≤top B*n+scale B*count B := by
  have d := data hb ht
  have he := d.plane
  have hu := Glaze.endpoint f n
  rw [hf,ite_eq_right (by omega)] at hu
  have hm := (gap f.toState 0 n).2
  rw [Nat.zero_add,show reach f.toState 0=0 from rfl] at hm
  have hge : 11*reach f.toState n+7*time B=7*n+11*count B → time B≤n :=
    fun h => (earliest hb ht ((face_iff hb ht f hd hf n).mp h)).1
  refine ⟨by omega,?_⟩
  unfold scale top
  by_cases hs : Short B
  · rw [ite_eq_left hs,ite_eq_left hs]
    have := d.small.mp hs
    omega
  · rw [ite_eq_right hs,ite_eq_right hs]
    have := d.gap.2
    omega

#print axioms data
#print axioms sample
#print axioms earliest
#print axioms face_iff
#print axioms planes
end LangtonsAnt.Oblique.Clock.Snow.Rise
