import TipOriginal
import RecordPersist

/-!
# Saturation of a translating orbit's record schedule
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip

open Span

def Train (v : View) (t q : Nat) := ∀ i, v.front (t+i) ↔ i%q=0

variable {v : View} {u t q k P : Nat} {w : Point}

private theorem repeated_hits (h : HighwayFrom v.s u P w) (hp : 0<P) (ht : u+P≤t)
    (hh : ∀ j<k, v.front (t+q*j)) (a : Nat) (j : Nat) (hj : j<k) :
    v.front (t+P*a+q*j) := by
  rw [Nat.add_right_comm]
  exact record_persist_multiple (s:=v.s) (a:=v.a) (b:=v.b) (c:=v.c) (d:=v.d)
    (t:=t+q*j) h hp (by omega) (hh j hj) (Nat.dvd_mul_right _ _)

private theorem no_room {L : List Nat} (hq : 0<q) (hl : L.length=k)
    (hh : ∀ j<k, q*j∈L) {i : Nat} (hi : i∈L) : i%q=0 := by
  let A := (List.range k).map (q*·)
  have ha : A.Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {i j} hij => Nat.ne_of_lt
      (Nat.mul_lt_mul_of_pos_left hij hq)) List.pairwise_lt_range
  by_cases he : i∈A
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    exact Nat.mul_mod_right _ _
  have hs : i::A ⊆ L := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact hh j (List.mem_range.mp hj)
  have := (List.nodup_cons.mpr ⟨he,ha⟩).length_le_of_subset hs
  simp only [A,List.length_cons,List.length_map,List.length_range,hl] at this
  omega

/-- After one translating block, it is enough to see all the expected
marks in one period. There is no need to assume that off-phase bits vanish:
an extra mark would persist into a full later period. -/
theorem saturated (h : HighwayFrom v.s u (q*k) w) (hq : 0<q) (hk : 0<k)
    (hm : w.1.natAbs+w.2.natAbs=k) (ht : u+q*k≤t) (hh : ∀ j<k, v.front (t+q*j)) :
    Train v t q := by
  let P := q*k
  have hp : 0<P := Nat.mul_pos hq hk
  have hr := repeated_hits h hp ht hh
  intro i
  constructor
  · intro hi
    obtain ⟨W,_,_,hc⟩ := event_schedule h v.a v.b v.c v.d
    let a := W+i/P
    have hw : W≤t+P*a := by
      exact Nat.le_trans (Nat.le_add_right W (i/P))
        (Nat.le_trans (Nat.le_mul_of_pos_left a hp) (Nat.le_add_left _ _))
    have hl := hc _ hw 1
    rw [Nat.mul_one,hm,Nat.one_mul] at hl
    have he := record_persist_multiple (s:=v.s) (a:=v.a) (b:=v.b) (c:=v.c) (d:=v.d)
      (t:=t+i) h hp (by omega) hi (Nat.dvd_mul_right _ W)
    have hv : t+i+q*k*W=t+P*a+i%P := by
      have hu := Nat.div_add_mod i P
      change t+i+P*W=_
      rw [show P*a=P*W+P*(i/P) from Nat.mul_add ..]
      omega
    rw [hv] at he
    have hz : i%P∈events v.s v.a v.b v.c v.d (t+P*a) P :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt i hp),he⟩
    rw [←Nat.mod_mod_of_dvd i (show q∣P from Nat.dvd_mul_right ..)]
    apply no_room hq hl _ hz
    intro j hj
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mul_lt_mul_of_pos_left hj hq),hr a j hj⟩
  intro hi
  have he : t+i=t+q*k*(i/P)+q*((i%P)/q) := by
    have hu := Nat.div_add_mod i P
    have hv := Nat.mod_add_div (i%P) q
    rw [Nat.mod_mod_of_dvd i (show q∣P from Nat.dvd_mul_right ..),hi] at hv
    change _=t+P*(i/P)+_
    omega
  rw [he]
  exact hr _ _ ((Nat.div_lt_iff_lt_mul hq).mpr (by rw [Nat.mul_comm k];exact Nat.mod_lt i hp))

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.saturated
