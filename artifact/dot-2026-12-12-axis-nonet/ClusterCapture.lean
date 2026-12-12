import ClusterFlight

/-!
# Capture from a certified cluster plan

Only this one finite prefix is inspected. There is no periodicity,
finite-support or transverse-width assumption. Whiteness on and east of X
is required at the beginning, not between individual entries.
-/

namespace LangtonsAnt.FreshPieces.Cluster
open EastExcursionReplay

variable {R : Plan} {s : State} {X Y : Int} {N n t : Nat}

private theorem mono_entries (s : State) (X : Int) {i j : Nat} (hij : i≤j) :
    (eastEntries X s i).length ≤ (eastEntries X s j).length := by
  have h : (eastEntries X s i).Nodup := List.filter_sublist.nodup List.nodup_range
  apply h.length_le_of_subset
  intro e he
  obtain ⟨hn,hc⟩ := mem_eastEntries.mp he
  exact mem_eastEntries.mpr ⟨by omega,hc⟩

private theorem tick {e : Nat} (hc : Crossing X s e) (ht : t ≤ e) :
    (eastEntries X s t).length+1 ≤ (eastEntries X s (e+1)).length := by
  have hnd : (eastEntries X s t).Nodup := List.filter_sublist.nodup List.nodup_range
  have hd : (e::eastEntries X s t).Nodup :=
    List.nodup_cons.mpr ⟨fun h => by have := (mem_eastEntries.mp h).1; omega,hnd⟩
  have hsub : e::eastEntries X s t ⊆ eastEntries X s (e+1) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact mem_eastEntries.mpr ⟨by omega,hc⟩
    · obtain ⟨hn,h⟩ := mem_eastEntries.mp hi
      exact mem_eastEntries.mpr ⟨by omega,h⟩
  exact hd.length_le_of_subset hsub

private theorem collect (hr : Valid R) (hc₀ : Passes R R.fuel 1 0 0 (0,16) .east)
    (he : X+(R.reach:Int) ≤ (run s N).pos.1)
    (hn : n ≤ R.budget) (ht : t≤N) (hw : (run s t).pos.1 < X)
    (hp : Packed R X (axisParity s) n (run s t).board)
    (hpaid : ¬ Arrived s X N) :
    R.budget+1+(eastEntries X s t).length ≤ n+(eastEntries X s N).length := by
  generalize hlen : R.budget-n=k
  induction k generalizing n t with
  | zero =>
    obtain ⟨e,h₁,h₂,hc,_⟩ := entry (N:=N) (by omega) ht hw
    have := tick hc h₁
    have := mono_entries s X h₂
    omega
  | succ k ih =>
    obtain ⟨e,h₁,h₂,hc,hb⟩ := entry (N:=N) (by omega) ht hw
    have hp' : Packed R X (axisParity s) n (run s (e+1)).board := by
      intro hk
      obtain ⟨P,ha,ha'⟩ := hp hk
      exact ⟨P,ha,fun r hr => by rw [←hb r hr]; exact ha' r hr⟩
    obtain ⟨hxe,hde⟩ := crossing_pose hc
    obtain ⟨u,hu,hu',hux,hup⟩ :=
      (launch hr hc₀ hp' (congrArg Prod.fst hxe) hde (by omega) h₂ he).resolve_left hpaid
    have := tick hc h₁
    have := mono_entries s X hu
    have := ih (n:=n+1) (by omega) hu' hux hup (by omega)
    omega

theorem seed_before (hr : Valid R) (hc₀ : Passes R R.fuel 1 0 0 (0,16) .east)
    (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (he : X+(R.reach:Int) ≤ (run s N).pos.1)
    (hc : (eastEntries X s N).length ≤ R.budget) :
    Arrived s X N := by
  by_cases hp : Arrived s X N
  · exact hp
  have hzero : Packed R X (axisParity s) 0 (run s 0).board := by
    intro _
    exact ⟨_,.nil,fun r hr => by simp [hw r hr]⟩
  have h := collect hr hc₀ he (Nat.zero_le R.budget) (Nat.zero_le N) hx hzero hp
  omega

#print axioms seed_before
end LangtonsAnt.FreshPieces.Cluster
