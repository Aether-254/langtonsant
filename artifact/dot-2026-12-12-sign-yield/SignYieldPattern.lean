import SignYieldWindow

/-!
# Exact per-phase template of the finite endpoint correction

The template uses only the persistent graph with its offsets.
It is not an effective finite-history algorithm.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Profiles

open Bilateral Bilateral.Active Limit Limit.Age

variable {s z : State} {T W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

def Flag (s : State) (P t i : Nat) :=
  ∀ b, b<i → ¬Line s P ((t+b)%P) (i-b)

noncomputable def pattern (s : State) (P t n : Nat) :=
  tally (Flag s P t) 0 n

theorem match_flag
    (h : ∀ u d, a≤u → 0<d → u+d<a+n → (Hit z u d ↔ Line s P ((r+u)%P) d))
    (hi : i<n) :
    First z a (a+i) ↔ Flag s P (r+a) i := by
  constructor
  · intro hf b hb hl
    have hx := (h (a+b) (i-b) (by omega) (by omega) (by omega)).mpr
      (by rwa [← Nat.add_assoc])
    rw [Hit,Delta.Same,show a+b+(i-b)=a+i by omega] at hx
    exact hf _ (by omega) (by omega) hx.symm
  intro hf j hj ho he
  obtain ⟨b,rfl⟩ := Nat.le.dest hj
  apply hf b (by omega)
  rw [Nat.add_assoc]
  apply (h (a+b) (i-b) (by omega) (by omega) (by omega)).mp
  rw [Hit,Delta.Same,show a+b+(i-b)=a+i by omega]
  exact he.symm

theorem pattern_iff
    (h : ∀ u d, a≤u → 0<d → u+d<a+n → (Hit z u d ↔ Line s P ((r+u)%P) d)) :
    size z a n = pattern s P (r+a) n := by
  rw [count]
  unfold pattern
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih (fun u d hu hd hh => h u d hu hd (by omega))
    rw [tally,tally,he,Nat.zero_add,propext (match_flag h (Nat.lt_succ_self n))]

theorem pattern_shift (s : State) (he : t%P=r%P) (n : Nat) :
    pattern s P t n = pattern s P r n := by
  have hx : Flag s P t = Flag s P r := by
    funext i
    unfold Flag
    simp only [Nat.add_mod_eq_add_mod_right _ he]
  unfold pattern
  rw [hx]

theorem window_pattern (h : Stable s P) (hp : 0<P) (n : Nat) :
    ∃ B, ∀ a, B≤a → size s a n = pattern s P a n := by
  obtain ⟨B,hh⟩ := window_lines h hp n
  refine ⟨B,?_⟩
  intro a ha
  have ht := pattern_iff (a:=a) (n:=n) (s:=s) (z:=s) (P:=P) (r:=0)
    (fun i d hi hd hn => by rw [Nat.zero_add];exact hh i d (by omega) hd (by omega))
  rwa [Nat.zero_add] at ht

theorem limit_pattern (h : Stable s P) (hz : Phase s P r z) (a n : Nat) :
    size z a n = pattern s P (r+a) n :=
  pattern_iff (fun i _ _ hd _ => hz.hit h i hd)

theorem Fit.add (h : Fit s P W z r a (m+n)) (hm : W≤m) :
    size z a (m+n) = size z a m + quota s P (r+a+m) n := by
  rw [count,count,split,Nat.add_assoc r a m,←shifted]
  apply congrArg (tally (First z a) a m + ·)
  apply Nat.le_antisymm
  · exact compare (fun i hi hj => h.last i (by omega) (by omega))
  exact compare (fun i hi hj => h.first i (by omega) (by omega))

theorem Fit.period (h : Fit s P W z r a (m+P)) (hm : W≤m) :
    size z a (m+P) = size z a m + rate s P := by
  rw [h.add hm,rotate]

end LangtonsAnt.SignTrace.Grid.Local.Quota.Profiles
