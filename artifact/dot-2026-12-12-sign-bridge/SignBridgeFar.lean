import SignBridgeClock

/-!
# Spatial obstruction at every sufficiently late cut

No assumption of a stable Hamming horizon is needed here. The finite
exception count starts only after a chosen reset's first-use deadline.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus Onset.Cost

variable {s : State} {i j k T n a b N R P : Nat} {p : Point}

def Far (s : State) (T R n : Nat) :=
  ∃ i j, T≤i ∧ Span s n i j ∧ ¬Near (run s n).pos (run s i).pos R

theorem bounded (h : Tight (run s n) R) (T : Nat) : ¬Far s T R n := by
  rintro ⟨i,j,_,hh,hu⟩
  exact hu (h _ hh.used)

theorem far_iff (hd : Soon (run s T) N) (hn : T+N≤n) :
    ¬Far s T R n ↔ Tight (run s n) R := by
  refine ⟨?_,fun h => bounded h T⟩
  intro h p hp
  obtain ⟨i,j,hi,rfl,hh⟩ := (exactly hd hn).mp hp
  exact Classical.byContradiction fun he => h ⟨_,_,hi,hh,he⟩

theorem outside (hs : Supply s) (hm : ¬Moves s) (T R : Nat) :
    ∃ B, ∀ n, B≤n → Far s T R n := by
  obtain ⟨N,hd⟩ := deadline (hs.later T)
  obtain ⟨V,hv⟩ := distant hm R
  refine ⟨max V (T+N),?_⟩
  intro n hn
  obtain ⟨p,hp,hu⟩ := hv n (by omega)
  obtain ⟨i,j,hi,rfl,hh⟩ := (exactly hd (show T+N≤n by omega)).mp hp
  exact ⟨_,_,hi,hh,hu⟩

theorem inside (hs : Supply s) (hm : Moves s) :
    ∃ R V, ∀ T n, V≤n → ¬Far s T R n := by
  obtain ⟨V,P,v,hp,_,hh⟩ := hm
  exact ⟨radius P v,V,fun T _ hn => bounded (all_late hh hp hs hn) T⟩

theorem spatial_iff (hs : Supply s) :
    ¬Moves s ↔ ∀ T R, ∃ B, ∀ n, B≤n → Far s T R n := by
  refine ⟨outside hs,?_⟩
  intro h hm
  obtain ⟨R,V,hv⟩ := inside hs hm
  obtain ⟨B,hb⟩ := h 0 R
  exact hv 0 (max V B) (by omega) (hb _ (by omega))

theorem spatial_cost (hm : ¬Moves s) (hd : Soon (run s T) N)
    {l : List Nat} (hl : l.Nodup)
    (hh : ∀ n∈l, T+N≤n ∧ ¬Far s T R n) : l.length≤2^((2*R+1)^2) := by
  apply (square_code R).before_first hl
  · intro n hn
    exact (far_iff hd (hh n hn).1).mp (hh n hn).2
  exact fun n _ he => hm ⟨n,he⟩

end LangtonsAnt.SignTrace.Grid.Local.Bridge
