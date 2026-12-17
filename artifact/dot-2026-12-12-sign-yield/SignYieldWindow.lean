import SignTraceQuota

/-!
# Comparing a query window to its persistent phase template

The template is exact for all positive gaps internal to this window.
An incoming persistent edge can begin before the window, but this
exception is confined to the first W indices.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Profiles

open Bilateral Bilateral.Active Limit Limit.Age

variable {s z : State} {T W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

structure Fit (s : State) (P W : Nat) (z : State) (r a n : Nat) : Prop where
  first : ∀ i, a≤i → i<a+n → Mark s P (r+i) → First z a i
  last : ∀ i, a+W≤i → i<a+n → First z a i → Mark s P (r+i)

theorem fit (hb : ∀ t d, Line s P t d → d≤W)
    (h : ∀ i d, a≤i → 0<d → i+d<a+n → (Hit z i d ↔ Line s P ((r+i)%P) d)) :
    Fit s P W z r a n := by
  constructor
  · intro j hj hn hm i hi ho he
    let d := j-i
    have hd : 0<d := by unfold d;omega
    have hh : Hit z i d := by
      rw [Hit,Delta.Same,show i+d=j by unfold d;omega]
      exact he.symm
    apply hm ((r+i)%P)
    exact ⟨d,(h i d hi hd (by unfold d;omega)).mp hh,by
      rw [Nat.mod_add_mod,show r+i+d=r+j by unfold d;omega]⟩
  intro j hj hn hf
  rintro t ⟨d,hd,he⟩
  have hw := hb _ _ hd
  have hp := hd.2.1
  have ht : (r+(j-d))%P=t := by
    have hh := cancel (show (r+(j-d)+d)%P=(t+d)%P by rw [show r+(j-d)+d=r+j by omega,he])
    rwa [Nat.mod_eq_of_lt hd.1] at hh
  have hx := (h (j-d) d (by omega) hp (by omega)).mpr (by rwa [ht])
  rw [Hit,Delta.Same,show j-d+d=j by omega] at hx
  exact hf _ (by omega) (by omega) hx.symm

theorem finite_windows (h : Stable s P) (hp : 0<P)
    (hb : ∀ t d, Line s P t d → d≤W) (n : Nat) :
    ∃ B, ∀ a, B≤a → Fit s P W s 0 a n := by
  obtain ⟨B,hh⟩ := window_lines h hp n
  refine ⟨B,?_⟩
  intro a ha
  apply fit hb
  intro i d hi hd hn
  rw [Nat.zero_add]
  exact hh i d (by omega) hd (by omega)

theorem limit_windows (h : Stable s P) (hz : Phase s P r z)
    (hb : ∀ t d, Line s P t d → d≤W) (a n : Nat) :
    Fit s P W z r a n :=
  fit hb (fun i _ _ hd _ => hz.hit h i hd)

theorem shifted (s : State) (P r a n : Nat) :
    tally (fun i => Mark s P (r+i)) a n = quota s P (r+a) n := by
  unfold quota
  induction n with
  | zero => rfl
  | succ n ih => rw [tally,tally,ih,Nat.add_assoc]

theorem Fit.lower (h : Fit s P W z r a n) :
    quota s P (r+a) n ≤ size z a n := by
  rw [count,←shifted]
  exact compare h.first

theorem Fit.upper (h : Fit s P W z r a n) :
    size z a n ≤ quota s P (r+a) n + W := by
  let q := fun i => Mark s P (r+i)
  have hx : tally (fun i => First z a i ∧ ¬q i) a n ≤ W := by
    have hp : tally (fun i => First z a i ∧ ¬q i) a n ≤
        tally (fun i => First z a i ∧ ¬q i ∧ i<a+n) a n :=
      compare (fun _ _ hi he => ⟨he.1,he.2,hi⟩)
    exact Nat.le_trans hp (flat (fun i hi he => he.2.1 (h.last i hi he.2.2 he.1)) n)
  have := balance (First z a) q a n
  rw [count,←shifted]
  unfold q at *
  omega

end LangtonsAnt.SignTrace.Grid.Local.Quota.Profiles
