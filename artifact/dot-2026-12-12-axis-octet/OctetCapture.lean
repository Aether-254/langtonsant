import OctetFlight

/-!
# Eight east entries and one fresh cut force a directed standard seed

Only this one finite prefix is inspected. There is no periodicity,
finite-support or transverse-width assumption. Whiteness on and east of X
is required at the beginning, not between individual entries.
-/

namespace LangtonsAnt.FreshPieces.Octet
open EastExcursionReplay

variable {s : State} {X Y : Int} {N n t : Nat}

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

private theorem collect (he : X+18 ≤ (run s N).pos.1)
    (hn : n ≤ 8) (ht : t≤N) (hw : (run s t).pos.1 < X)
    (hp : Packed X (axisParity s) n (run s t).board)
    (hpaid : ¬ Arrived s X N) :
    9+(eastEntries X s t).length ≤ n+(eastEntries X s N).length := by
  generalize hlen : 8-n=k
  induction k generalizing n t with
  | zero =>
    obtain ⟨e,h₁,h₂,hc,_⟩ := entry (N:=N) (by omega) ht hw
    have := tick hc h₁
    have := mono_entries s X h₂
    omega
  | succ k ih =>
    obtain ⟨e,h₁,h₂,hc,hb⟩ := entry (N:=N) (by omega) ht hw
    have hp' : Packed X (axisParity s) n (run s (e+1)).board := by
      intro hk
      obtain ⟨P,ha,ha'⟩ := hp hk
      exact ⟨P,ha,fun r hr => by rw [←hb r hr]; exact ha' r hr⟩
    obtain ⟨hxe,hde⟩ := crossing_pose hc
    obtain ⟨u,hu,hu',hux,hup⟩ :=
      (launch hp' (congrArg Prod.fst hxe) hde (by omega) h₂ he).resolve_left hpaid
    have := tick hc h₁
    have := mono_entries s X hu
    have := ih (n:=n+1) (by omega) hu' hux hup (by omega)
    omega

theorem seed_before (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (he : X+18 ≤ (run s N).pos.1)
    (hc : (eastEntries X s N).length ≤ 8) :
    Arrived s X N := by
  by_cases hp : Arrived s X N
  · exact hp
  have hzero : Packed X (axisParity s) 0 (run s 0).board := by
    intro _
    exact ⟨_,.nil,fun r hr => by simp [hw r hr]⟩
  have h := collect he (by decide : 0≤8) (Nat.zero_le N) hx hzero hp
  omega

theorem sparse_cut (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (he : X+18 ≤ (run s N).pos.1)
    (hc : (eastEntries X s N).length ≤ 8) :
    (∃ T, StandardHighwayFrom s T (2,2)) ∨ (∃ T, StandardHighwayFrom s T (2,-2)) :=
  (seed_before hx hw he hc).standard

theorem rotated_sparse_cut (r : Direction)
    (hx : (rotateState r s).pos.1 < X)
    (hw : ∀ p : Point, X ≤ p.1 → (rotateState r s).board p=false)
    (he : X+18 ≤ (run (rotateState r s) N).pos.1)
    (hc : (eastEntries X (rotateState r s) N).length ≤ 8) :
    (∃ T, StandardHighwayFrom s T (rotatePoint (inverseRotation r) (2,2))) ∨
    (∃ T, StandardHighwayFrom s T (rotatePoint (inverseRotation r) (2,-2))) := by
  rcases sparse_cut hx hw he hc with ⟨T,h⟩|⟨T,h⟩
  · exact .inl ⟨T,by simpa only [rotateState_inverse] using h.rotate (inverseRotation r)⟩
  · exact .inr ⟨T,by simpa only [rotateState_inverse] using h.rotate (inverseRotation r)⟩

theorem ninth_entry (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (he : X+18 ≤ (run s N).pos.1)
    (hn : ¬ EventuallyStandard s) : 9 ≤ (eastEntries X s N).length := by
  apply Nat.le_of_not_lt
  intro h
  rcases sparse_cut hx hw he (by omega) with ⟨T,hT⟩|⟨T,hT⟩
  · exact hn ⟨T,(2,2),by unfold DiagonalDrift; decide,hT⟩
  · exact hn ⟨T,(2,-2),by unfold DiagonalDrift; decide,hT⟩

#print axioms seed_before
#print axioms sparse_cut
#print axioms rotated_sparse_cut
#print axioms ninth_entry

end LangtonsAnt.FreshPieces.Octet
