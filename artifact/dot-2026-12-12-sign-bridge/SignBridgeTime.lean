import SignBridgeFar

/-!
# Asymmetric time-only obstruction

A black bracket reaching strictly beyond both a-step and b-step
margins at n is exactly a missed deadline in the half-open window
[n-a,n+b+1), once the required prior visits are available.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus Onset.Cost

variable {s : State} {i j k T n a b N R P : Nat} {p : Point}

def Wide (s : State) (T a b n : Nat) :=
  ∃ i j, T≤i ∧ Span s n i j ∧ i+a<n ∧ n+b<j

theorem Span.move (h : Span s n i j) (hi : i<k) (hj : k≤j) :
    Span s k i j := ⟨h.toNext,hi,hj,h.through hi hj⟩

theorem narrow (hn : a≤n) (hd : Soon (run s (n-a)) (a+b+1)) (T : Nat) :
    ¬Wide s T a b n := by
  rintro ⟨i,j,_,hh,hi,hj⟩
  obtain ⟨k,hk,hp⟩ := visit_iff.mp (hd _
    (hh.move (show i<n-a by omega) (by omega)).used)
  rw [←run_add] at hp
  exact hh.clear _ (by omega) (by omega) hp

theorem time_iff (hd : Soon (run s T) N) (hn : T+N+a≤n) :
    ¬Wide s T a b n ↔ Soon (run s (n-a)) (a+b+1) := by
  refine ⟨?_,fun h => narrow (by omega) h T⟩
  intro h p hp
  obtain ⟨i,j,hi,rfl,hh⟩ := (exactly hd (show T+N≤n-a by omega)).mp hp
  have hx := hh.left
  have hy := hh.right
  have hj : j≤n+b := Nat.le_of_not_gt fun hq =>
    h ⟨_,_,hi,hh.move (by omega) (by omega),by omega,hq⟩
  apply visit_iff.mpr
  exact ⟨j-(n-a),by omega,by rw [←run_add,Nat.add_sub_cancel' hy,hh.same]⟩

theorem temporal_cost (hm : ¬Moves s) (hd : Soon (run s T) N)
    {l : List Nat} (hl : l.Nodup) (hh : ∀ n∈l, T+N+a≤n ∧ ¬Wide s T a b n) :
    l.length≤2^(a+b+1) := by
  let m := l.map (fun n => n-a)
  have hu : m.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hl
    intro i j hi hj hne he
    have hx := (hh _ hi).1
    have hy := (hh _ hj).1
    change i-a=j-a at he
    exact hne (by omega)
  have he : m.length=l.length := List.length_map _
  rw [←he]
  apply (tape_code (a+b+1)).before_first hu
  · intro k hk
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hk
    exact (time_iff hd (hh n hn).1).mp (hh n hn).2
  exact fun n _ he => hm ⟨n,he⟩

theorem wide_late (hs : Supply s) (hm : ¬Moves s) (T a b : Nat) :
    ∃ B, ∀ n, B≤n → Wide s T a b n := by
  obtain ⟨B,hb⟩ := outside hs hm T (max a b)
  refine ⟨B,?_⟩
  intro n hn
  obtain ⟨i,j,hi,hh,hu⟩ := hb n hn
  have ha := hh.margins hu
  exact ⟨_,_,hi,hh,by omega,by omega⟩

end LangtonsAnt.SignTrace.Grid.Local.Bridge
