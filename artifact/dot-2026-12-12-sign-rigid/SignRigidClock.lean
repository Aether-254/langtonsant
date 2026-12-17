import SignRigidGuide

/-!
# Only the five-move scalar need be observed

All shorter reset windows agree on every board, since no nonzero
separation below four can close. Pointwise period P of the rolling
five-move scalar is therefore exactly the four-step probe period.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid

def Repeats (s : State) (T P : Nat) :=
  ∀ i, T≤i → (Hit s i 4 ↔ Hit s (i+P) 4)

def Marker (s z : State) (N : Nat) :=
  ∀ B, ∃ t, B≤t ∧ Seeded s z t N

variable {s z : State} {t P T U d N B : Nat}

theorem common (s z : State) (T U : Nat) : Strip s z T U 4 := by
  apply window.mpr
  intro a d hd
  by_cases he : d=0
  · subst d
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  constructor <;> intro h <;> have hh := Wall.clock h <;> omega

theorem scalar : Strip s z T U 5 ↔ ∀ a, H s (T+a) 5=H z (U+a) 5 := by
  refine ⟨fun h a => h a 5 (by omega),?_⟩
  intro h a j hj
  by_cases he : j=5
  · subst j
    exact h a
  exact common s z T U a j (by omega)

theorem probe_window : Repeats s T P ↔ Strip s s T (T+P) 5 := by
  rw [at_start]
  constructor
  · intro h i j hi hj
    by_cases he : j=4
    · subst j
      exact h i hi
    exact at_start.mp (common s s T (T+P)) i j hi (by omega)
  exact fun h i hi => h i _ hi (by omega)

theorem fixed_scalar : Fixed s P 4 ↔ ∃ T, ∀ i, T≤i → H s i 5=H s (i+P) 5 := by
  constructor
  · rintro ⟨T,h⟩
    refine ⟨T,?_⟩
    intro i hi
    obtain ⟨a,rfl⟩ := Nat.le.dest hi
    rw [show T+a+P=T+P+a by omega]
    exact scalar.mp (probe_window.mp h) a
  rintro ⟨T,h⟩
  refine ⟨T,probe_window.mpr (scalar.mpr ?_)⟩
  intro a
  rw [show T+P+a=T+a+P by omega]
  exact h _ (by omega)

/-- A prefix with P+3 reads determines all P initial four-step
coincidences, including the one starting at P−1. -/
theorem launch (hp : 0<P) (ht : T≤t) (hs : Repeats s T P) (hz : Repeats z 0 P)
    (hn : P+3≤N) (he : Seeded s z t N) : Probes s z t := by
  intro i
  have hr := Nat.mod_lt i hp
  have hdiv := Nat.dvd_mul_right P (i/P)
  have hu := iterate hs (show T≤t+i%P by omega) hdiv
  have hv := iterate hz (show 0≤i%P by omega) hdiv
  rw [Nat.add_assoc,Nat.mod_add_div] at hu
  rw [Nat.mod_add_div] at hv
  exact hu.symm.trans ((observe he (show i%P+4≤N by omega)).trans hv)

theorem follow (hp : 0<P) (hs : Fixed s P 4) (hz : Repeats z 0 P)
    (hn : P+3≤N) (hg : Guide z N) (hm : Marker s z N) (B : Nat) :
    ∃ t, B≤t ∧ ∀ n, readColor s (t+n)=readColor z n := by
  obtain ⟨T,ht⟩ := hs
  obtain ⟨t,hu,he⟩ := hm (max B T)
  exact ⟨t,by omega,propagate hg (launch hp (by omega) ht hz hn he) he⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid
