import SignEdgeStable

/-!
# Common edge cutoff versus translating period

A late consecutive directed-edge match need only survive as a match,
not necessarily as consecutive occurrences. Forward propagation starts
one step after the edge cutoff. The eventual physical onset can be later.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Edge

open Bilateral Bilateral.Active Limit.Interlace Limit.Interlace.Labels

variable {s z : State} {P T U V i j a b d n m k : Nat}

def Gap (s : State) (P d : Nat) :=
  ∃ T, ∀ i, T≤i → Again s i (i+d) → arc s (i+P)=arc s (i+d+P)

theorem by_gap : Stable s P ↔ ∀ d, Gap s P d := by
  rw [stable_iff]
  constructor
  · intro h d
    obtain ⟨T,ht⟩ := h (d+1)
    exact ⟨T,fun i hi he => ht i _ hi (by omega) he⟩
  intro h n
  induction n with
  | zero => exact ⟨0,by intro i j hi hd;omega⟩
  | succ n ih =>
    obtain ⟨B,hb⟩ := ih
    obtain ⟨T,ht⟩ := h n
    refine ⟨max B T,?_⟩
    intro i j hi hd he
    by_cases hh : j-i<n
    · exact hb i j (by omega) hh he
    have := he.order
    have hu : j=i+n := by omega
    subst j
    exact ht i (by omega) he

theorem of_forward (h : Forward s T P) : All s T P := by
  intro i j hi he
  have ho := he.order
  obtain ⟨hx,hy⟩ := ends.mp he.same
  apply ends.mpr
  rw [show i+P+1=i+1+P by omega,show j+P+1=j+1+P by omega]
  exact ⟨h i j hi (by omega) hx,h (i+1) (j+1) (by omega) (by omega) hy⟩

theorem All.forward (h : All s T P) : Forward s (T+1) P := by
  apply detect.mpr
  rintro ⟨i,j,hi,he⟩
  have hh : Holds s T (j+1) (j+1) (fun k => node s (k+P)) := by
    intro a b ha _ _ hu
    obtain ⟨hx,hy⟩ := ends.mp (h _ _ ha hu)
    exact ⟨hx,by dsimp only;rw [show a+1+P=a+P+1 by omega,show b+1+P=b+P+1 by omega];exact hy⟩
  exact he.shifted (hh.adjacent hi (by omega) (by omega) he.toNext)

theorem geometry : (∃ T, All s T P) ↔ ∃ T, Equal s s T (T+P) := by
  rw [←metric]
  exact ⟨fun ⟨_,h⟩ => ⟨_,h.forward⟩,fun ⟨_,h⟩ => ⟨_,of_forward h⟩⟩

theorem translation (hs : Supply s) :
    (∃ T, All s T P) ↔ ∃ U v, HighwayFrom s U P v :=
  geometry.trans (metric.symm.trans (criterion (Bridge.supply.mp hs)))

theorem All.onset (hs : Supply s) (h : All s T P) :
    ∃ U v, T+1≤U ∧ HighwayFrom s U P v :=
  Grid.motion (Bridge.supply.mp hs) h.forward

theorem split (h : Split s P i j) (hi : 0<i) :
    ∃ a b, (a=i-1 ∧ b=j-1 ∨ a=i ∧ b=j) ∧ b-a=j-i ∧
      Again s a b ∧ arc s (a+P)≠arc s (b+P) := by
  have hj := h.order
  rcases exactly_one h.toNext hi with ⟨hp,_⟩|⟨hp,_⟩
  · refine ⟨i-1,j-1,.inl ⟨rfl,rfl⟩,by omega,hp,?_⟩
    intro he
    have hh := (ends.mp he).2
    rw [show i-1+P+1=i+P by omega,show j-1+P+1=j+P by omega] at hh
    exact h.shifted hh
  exact ⟨i,j,.inr ⟨rfl,rfl⟩,rfl,hp,fun he => h.shifted (ends.mp he).1⟩

theorem escaping (hs : Supply s) (h : Stable s P) (hp : 0<P)
    (hn : ¬∃ U v, HighwayFrom s U P v) (B : Nat) :
    ∃ a b, B≤a ∧ B<b-a ∧ Again s a b ∧ arc s (a+P)≠arc s (b+P) := by
  obtain ⟨i,j,hi,hj,he,_,_⟩ := long_split h hp (Bridge.supply.mp hs) hn (B+1)
  obtain ⟨a,b,hh,hl,hu,hv⟩ := split he (by omega)
  exact ⟨a,b,by omega,by omega,hu,hv⟩

end LangtonsAnt.SignTrace.Grid.Local.Edge
