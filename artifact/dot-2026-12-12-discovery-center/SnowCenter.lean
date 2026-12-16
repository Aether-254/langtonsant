import SnowGlaze

/-!
# When can a discovery tariff be attained?

Write U(B) and V(B) for the observation time and discovery count
of the simultaneous extremizer. The two endpoint planes bound
all possible (n,reach n) pairs. Strictly between their two slopes
there can be just one pair in the equality set.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Center
open Survey

def time (B : Nat) := if B=0 then 8 else 8*B+3
def count (B : Nat) := if B=0 then 7 else 6*B+4

variable {B q p n V t m : Nat}

theorem sample (B : Nat) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧ reach f.toState (time B)=count B := by
  by_cases h : B=0
  · subst B
    obtain ⟨hd,hb,_,hv,_⟩ := Rail.even 0
    exact ⟨Rail.evenLine 0,hd,hb,hv⟩
  · obtain ⟨hd,hb,_,hv,_⟩ := Rail.odd (show 0<B by omega)
    exact ⟨Rail.oddLine B,hd,hb,by simpa [time,count,h] using hv⟩

theorem tariff (hq : 11*p≤7*q) (B : Nat) :
    q*count B=p*time B+Snow.price p q B := by
  by_cases h : B=0
  · simp only [h,count,time,Snow.price,ite_true,Nat.mul_zero,Nat.zero_add]
    omega
  · rw [count,time,ite_eq_right h,ite_eq_right h]
    exact Glaze.rail_price hq (by omega)

theorem endpoints (f : FiniteState) (n : Nat) :
    5*reach f.toState n+3*time f.black.length≤3*n+5*count f.black.length ∧
    11*reach f.toState n+7*time f.black.length≤7*n+11*count f.black.length := by
  have hl := Hail.finite (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) n
  have hu := Glaze.endpoint f n
  unfold time count
  by_cases h : f.black.length=0
  · rw [ite_eq_left h] at hu
    rw [ite_eq_left h,ite_eq_left h]
    omega
  · rw [ite_eq_right h] at hu
    rw [ite_eq_right h,ite_eq_right h]
    omega

private theorem separated (hp : 3*q<5*p) (hq : 11*p<7*q)
    (hl : 5*V+3*t≤3*n+5*m) (hu : 11*V+7*t≤7*n+11*m)
    (he : q*V+p*t=p*n+q*m) : n=t ∧ V=m := by
  have ht : n=t := by
    by_cases hn : t<n
    · have hh := Nat.mul_lt_mul_of_pos_right hp (show 0<n-t by omega)
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hh
      have hs := Nat.mul_le_mul_left q hl
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm q 3,Nat.mul_left_comm q 5,
        Nat.mul_left_comm q 3,Nat.mul_left_comm q 5] at hs
      omega
    by_cases hm : n<t
    · have hh := Nat.mul_lt_mul_of_pos_right hq (show 0<t-n by omega)
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hh
      have hs := Nat.mul_le_mul_left q hu
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm q 7,Nat.mul_left_comm q 11,
        Nat.mul_left_comm q 7,Nat.mul_left_comm q 11] at hs
      omega
    omega
  subst n
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega : 0<q) (by omega)⟩

theorem interior (hp : 3*q<5*p) (hq : 11*p<7*q) (f : FiniteState) (n : Nat) :
    q*reach f.toState n=p*n+Snow.price p q f.black.length ↔
      n=time f.black.length ∧ reach f.toState n=count f.black.length := by
  have hc := tariff (Nat.le_of_lt hq) f.black.length
  constructor
  · intro he
    obtain ⟨hl,hu⟩ := endpoints f n
    exact separated hp hq hl hu (by omega)
  · rintro ⟨hn,hv⟩
    rw [hv,hn]
    exact hc

theorem simultaneous (hp : 3*q<5*p) (hq : 11*p<7*q) :
    (∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
       reach f.toState n=V ∧ q*reach f.toState n=p*n+Snow.price p q B) ↔
    n=time B ∧ V=count B := by
  constructor
  · rintro ⟨f,_,rfl,rfl,he⟩
    exact (interior hp hq f n).mp he
  · rintro ⟨rfl,rfl⟩
    obtain ⟨f,hd,hb,hv⟩ := sample B
    exact ⟨f,hd,hb,hv,by rw [hv];exact tariff (Nat.le_of_lt hq) B⟩

#print axioms sample
#print axioms tariff
#print axioms endpoints
#print axioms interior
#print axioms simultaneous
end LangtonsAnt.Oblique.Clock.Snow.Center

/-!
# Endpoints: an integral offset with opposite signs

The slack of the 5/8 inequality is already the desired
nonnegative integer. Thus no divisibility lemma is needed.
These are equivalences on the actual measured volume of the
specified state, not existence claims for arbitrary offsets.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Center
open Survey

def index (B n V : Nat) := 5*n+8*count B-(8*V+5*time B)

theorem measured (f : FiniteState) (n : Nat) :
    5*n+8*count f.black.length=8*reach f.toState n+5*time f.black.length+
      index f.black.length n (reach f.toState n) := by
  unfold index time count
  by_cases he : f.black.length=0
  · have h := bill (a:=9) (b:=16) (by decide) (by decide) (by decide) f n
    unfold Invoice at h
    rw [ite_eq_left he,ite_eq_left he]
    omega
  · have h := bill (a:=8) (b:=17) (by decide) (by decide) (by decide) f n
    unfold Invoice at h
    rw [ite_eq_right he,ite_eq_right he]
    omega

theorem early (f : FiniteState) (n : Nat) :
    11*reach f.toState n=7*n+Snow.price 7 11 f.black.length ↔
      ∃ k, n+11*k=time f.black.length ∧ reach f.toState n+7*k=count f.black.length := by
  have hc := tariff (by decide : 11*7≤7*11) f.black.length
  constructor
  · intro he
    have := measured f n
    exact ⟨index f.black.length n (reach f.toState n),by omega,by omega⟩
  · rintro ⟨k,ht,hv⟩
    omega

theorem late (f : FiniteState) (n : Nat) :
    5*reach f.toState n=3*n+Snow.price 3 5 f.black.length ↔
      ∃ j, n=time f.black.length+5*j ∧ reach f.toState n=count f.black.length+3*j := by
  have hc := tariff (by decide : 11*3≤7*5) f.black.length
  constructor
  · intro he
    have := measured f n
    exact ⟨index f.black.length n (reach f.toState n),by omega,by omega⟩
  · rintro ⟨j,ht,hv⟩
    omega

theorem blank (f : FiniteState) (hb : f.black.length=0) (n : Nat) :
    11*reach f.toState n=7*n+21 ↔ n=8 ∧ reach f.toState n=7 := by
  have h := early f n
  rw [hb] at h
  change (11*reach f.toState n=7*n+21 ↔ ∃ k, n+11*k=8 ∧ reach f.toState n+7*k=7) at h
  rw [h]
  constructor
  · rintro ⟨k,ht,hv⟩
    omega
  · rintro ⟨ht,hv⟩
    exact ⟨0,ht,hv⟩

theorem parameters (f : FiniteState) (hb : 0<f.black.length) (n : Nat) :
    11*reach f.toState n=7*n+10*f.black.length+23 ↔
      ∃ k, 2*k<f.black.length ∧ n+11*k=8*f.black.length+3 ∧
        reach f.toState n+7*k=6*f.black.length+4 := by
  have h := early f n
  have hn : f.black.length≠0 := Nat.ne_of_gt hb
  rw [time,count,ite_eq_right hn,ite_eq_right hn] at h
  have hp : Snow.price 7 11 f.black.length=10*f.black.length+23 := by
    rw [Snow.price,ite_eq_right hn];rfl
  rw [hp,←Nat.add_assoc] at h
  rw [h]
  constructor
  · rintro ⟨k,ht,hv⟩
    have hm := (gap f.toState 0 n).2
    rw [Nat.zero_add,show reach f.toState 0=0 from rfl] at hm
    exact ⟨k,by omega,ht,hv⟩
  · rintro ⟨k,_,ht,hv⟩
    exact ⟨k,ht,hv⟩

#print axioms measured
#print axioms early
#print axioms late
#print axioms blank
#print axioms parameters
end LangtonsAnt.Oblique.Clock.Snow.Center
