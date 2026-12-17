import SignSliceBox

/-!
# Moving-window and whole-reset comparisons

The per-length starts in Scan do not have to agree. By contrast
Uniform uses one common start for all radii.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice

open Bilateral Bilateral.Active Profiles

variable {s z : State} {T U L W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

def Band (s z : State) (T U n : Nat) :=
  ∀ a k, 0<k → 4*k+1≤n →
    size s (T+a) (4*k+1)%2=size z (U+a) (4*k+1)%2

def Check (s : State) (P i k : Nat) :=
  size s i (4*k+1)%2=size s (i+P) (4*k+1)%2

def Scan (s : State) (P : Nat) :=
  ∀ k, 0<k → ∃ B, ∀ i, B≤i → Check s P i k

def Uniform (s : State) (P T : Nat) :=
  ∀ i, T≤i → ∀ k, 0<k → Check s P i k

def Sizes (s : State) (P : Nat) :=
  ∀ m, ∃ B, ∀ i, B≤i → size s i m=size s (i+P) m

theorem band : Strip s z T U n ↔ Band s z T U n := by
  rw [window]
  constructor
  · intro h a k hk hn
    have hh : Pairs s z T U (a+(4*k+1)) n := fun i d _ hd => h i d hd
    exact (finite.mpr hh) a k hk (Nat.le_refl _) hn
  intro h a d hd
  have hh : Bits s z T U (a+d+1) n := fun i k hk _ hn => h i k hk hn
  exact (finite.mp hh) a d (by omega) hd

theorem full : Equal s z T U ↔
    ∀ a k, 0<k → size s (T+a) (4*k+1)%2=size z (U+a) (4*k+1)%2 := by
  rw [strips]
  exact ⟨fun h a k hk => band.mp (h (4*k+1)) a k hk (Nat.le_refl _),
    fun h _ => band.mpr (fun i k hk _ => h i k hk)⟩

theorem uniform : Equal s s T (T+P) ↔ Uniform s P T := by
  rw [full]
  constructor
  · intro h i hi k hk
    obtain ⟨a,rfl⟩ := Nat.le.dest hi
    unfold Check
    rw [show T+a+P=T+P+a by omega]
    exact h a k hk
  intro h a k hk
  rw [show T+P+a=T+a+P by omega]
  exact h (T+a) (by omega) k hk

theorem scan : Stable s P ↔ Scan s P := by
  constructor
  · intro h k hk
    obtain ⟨B,hb⟩ := h (4*k+1)
    refine ⟨B,?_⟩
    intro i hi
    obtain ⟨a,rfl⟩ := Nat.le.dest hi
    unfold Check
    rw [show B+a+P=B+P+a by omega]
    exact band.mp hb a k hk (Nat.le_refl _)
  intro h n
  let R := fun k i => 0<k ∧ ¬Check s P i k
  have hh (k : Nat) : ∃ B, ∀ i, B≤i → ¬R k i := by
    by_cases hk : 0<k
    · obtain ⟨B,hb⟩ := h k hk
      exact ⟨B,fun i hi hx => hx.2 (hb i hi)⟩
    exact ⟨0,fun _ _ hx => hk hx.1⟩
  obtain ⟨B,hb⟩ := Blink.union R (List.range n) hh
  refine ⟨B,band.mpr ?_⟩
  intro a k hk hn
  rw [show B+P+a=B+a+P by omega]
  exact Classical.byContradiction (fun he =>
    hb k (List.mem_range.mpr (by omega)) (B+a) (by omega) ⟨hk,he⟩)

theorem sizes : Stable s P ↔ Sizes s P := by
  constructor
  · intro h m
    obtain ⟨B,hb⟩ := h m
    refine ⟨B,?_⟩
    intro i hi
    obtain ⟨a,rfl⟩ := Nat.le.dest hi
    have hx : Pairs s s B (B+P) (a+m) m := fun i d _ hd => window.mp hb i d hd
    rw [show B+a+P=B+P+a by omega]
    exact hx.rows a m (Nat.le_refl _) (Nat.le_refl _)
  intro h
  apply scan.mpr
  intro k _
  obtain ⟨B,hb⟩ := h (4*k+1)
  exact ⟨B,fun i hi => congrArg (·%2) (hb i hi)⟩

theorem physical_iff (hs : Supply s) :
    (∃ T, Uniform s P T) ↔ ∃ U v, HighwayFrom s U P v := by
  rw [←criterion (Bridge.supply.mp hs),metric]
  exact ⟨fun ⟨T,h⟩ => ⟨T,uniform.mpr h⟩,fun ⟨T,h⟩ => ⟨T,uniform.mp h⟩⟩

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice
