import SnowSurf

/-!
# Rail-endpoint interpolation with at most one site of slack

Fix a rail charged k elbows. Compare the attained endpoints
at phases 0, 5, and (if k is positive) 11. These use different
seeds of the same exact total mark count. Interpolation means
a bound on the maximum over seeds, not an assertion that a
single orbit passes through all the stated values.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Jetty
open Survey Surf

def startAt (B k : Nat) := 8*B+3-11*k
def height (B k : Nat) := 6*B+4-7*k
def cap (B N : Nat) := (7*N+10*B+23)/11
def slack (δ : Nat) := if δ=2 ∨ δ=7 ∨ δ=8 then 1 else 0

variable {B N V k δ : Nat}

theorem older (hb : budget k≤B) : budget (k-1)≤B := by
  have ht : k-1-1≤k-1 := by omega
  have hh := Nat.mul_le_mul ht ht
  unfold budget spend at *
  omega

theorem upper (hv : Wins B N V) : V≤cap B N := by
  obtain ⟨⟨f,_,hb,he⟩,_⟩ := hv
  have := Glaze.finite (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) N
  unfold cap
  omega

theorem end0 (hb : budget k≤B) :
    startAt B k+11*k=8*B+3 ∧ height B k+7*k=6*B+4 ∧
      ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
        reach f.toState (startAt B k)=height B k := by
  obtain ⟨f,hf,he,n,hn,hv⟩ := family hb
  have ht : startAt B k=n := by unfold startAt;omega
  refine ⟨by omega,by unfold height;omega,f,hf,he,?_⟩
  rw [ht]
  unfold height
  omega

theorem end5 (hb : budget k≤B) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
        reach f.toState (startAt B k+5)=height B k+3 := by
  obtain ⟨f,n,hf,he,hn,hv,_,_⟩ := Harbor.turnmix k B 0 hb
  obtain ⟨ht,hh,_⟩ := end0 hb
  refine ⟨f,hf,by omega,?_⟩
  rw [show startAt B k+5=n by omega]
  omega

theorem end11 (hb : budget k≤B) (hk : 0<k) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
        reach f.toState (startAt B k+11)=height B k+7 := by
  obtain ⟨ht,hh,_⟩ := end0 hb
  obtain ⟨hs,hu,f,hf,he,hv⟩ := end0 (older hb)
  refine ⟨f,hf,he,?_⟩
  rw [show startAt B k+11=startAt B (k-1) by omega]
  omega

theorem approach (hv : Wins B N V) (m W : Nat)
    (h : ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧ reach f.toState m=W) :
    W≤V+(m-N) := by
  obtain ⟨f,hf,he,hh⟩ := h
  have ht := Harbor.truncate f.toState N m
  have hu := hv.2 f hf he
  omega

theorem limits (hb : budget k≤B) (hv : Wins B (startAt B k+δ) V) :
    height B k≤V ∧ height B k+3≤V+(5-δ) ∧
      (0<k → height B k+7≤V+(11-δ)) ∧
      V≤cap B (startAt B k+δ) ∧
      cap B (startAt B k+δ)=height B k+7*δ/11 := by
  obtain ⟨ht,hh,hi⟩ := end0 hb
  refine ⟨?_,?_,?_,upper hv,?_⟩
  · have := approach hv _ _ hi
    omega
  · have := approach hv _ _ (end5 hb)
    omega
  · intro hk
    have := approach hv _ _ (end11 hb hk)
    omega
  unfold cap
  omega

theorem interval (hb : budget k≤B) (hd : δ≤10) (hk : k=0 → δ≤5)
    (hv : Wins B (startAt B k+δ) V) :
    V≤cap B (startAt B k+δ) ∧ cap B (startAt B k+δ)≤V+slack δ := by
  obtain ⟨ha,hm,hf,hu,he⟩ := limits hb hv
  refine ⟨hu,?_⟩
  rw [he]
  unfold slack
  by_cases hp : k=0
  · have := hk hp
    split <;> omega
  have := hf (by omega)
  split <;> omega

theorem pinned (hb : budget k≤B) (hd : δ≤10) (hk : k=0 → δ≤5)
    (hr : δ≠2 ∧ δ≠7 ∧ δ≠8) (hv : Wins B (startAt B k+δ) V) :
    V=cap B (startAt B k+δ) := by
  have hh := interval hb hd hk hv
  unfold slack at hh
  split at hh <;> omega

#print axioms end0
#print axioms end5
#print axioms end11
#print axioms limits
#print axioms interval
#print axioms pinned
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Jetty

/-!
# Locate the bracket directly from N and B

The elbow count rounds (8B+3−N)/11 up, with zero as its lower
cutoff. The shifted residue is the phase in the chosen block.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Jetty
open Survey Surf

def elbows (B N : Nat) := (8*B+13-N)/11

def phase (B N : Nat) := N+11*elbows B N-(8*B+3)

variable {B N V : Nat}

theorem locate (hn : N≤8*B+8) (hb : budget (elbows B N)≤B) :
    N=startAt B (elbows B N)+phase B N ∧ phase B N≤10 ∧
      (elbows B N=0 → phase B N≤5) := by
  have hh := (end0 hb).1
  unfold phase elbows at *
  omega

theorem bracket (hn : N≤8*B+8) (hb : budget (elbows B N)≤B)
    (hv : Wins B N V) : V≤cap B N ∧ cap B N≤V+slack (phase B N) := by
  obtain ⟨ht,hd,hk⟩ := locate hn hb
  have hh := interval hb hd hk (V:=V) (by rw [←ht];exact hv)
  rw [←ht] at hh
  exact hh

theorem sharp (hn : N≤8*B+8) (hb : budget (elbows B N)≤B)
    (hr : phase B N≠2 ∧ phase B N≠7 ∧ phase B N≠8) :
    Wins B N (cap B N) := by
  obtain ⟨V,hv⟩ := best B N
  have hh := bracket hn hb hv
  have hf : slack (phase B N)=0 := by unfold slack;split <;> omega
  rw [show cap B N=V by omega]
  exact hv

theorem narrow (hn : N≤8*B+8) (hb : budget (elbows B N)≤B) :
    Wins B N (cap B N) ∨ Wins B N (cap B N-1) := by
  obtain ⟨V,hv⟩ := best B N
  have hh := bracket hn hb hv
  have hf : slack (phase B N)≤1 := by unfold slack;split <;> omega
  by_cases he : cap B N=V
  · exact .inl (by rw [he];exact hv)
  exact .inr (by rw [show cap B N-1=V by omega];exact hv)

#print axioms locate
#print axioms bracket
#print axioms sharp
#print axioms narrow
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Jetty
