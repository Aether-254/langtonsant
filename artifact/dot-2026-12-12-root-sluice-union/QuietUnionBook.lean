import QuietUnionSteady

/-!
# Exact reconstruction on four-transition gaps

A bracket for every hue suffices; the bracketing observations
may differ by hue. With both endpoint difference sets complete,
this applies to every intermediate snapshot in a gap of at
most four transitions.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankUnion
open RangePower.Root.Phase (Hue part total part_lengths)
open XorArea (support support_mem)
open Tubes (area)
noncomputable section

def Bracketed (s : State) (E : List View) (i : Nat) :=
  ∀ C, ∃ a z, a≤i ∧ i≤z ∧ z≤a+4 ∧ Covers s E C a ∧ Covers s E C z

def snapshot (s : State) (a : Nat) : View := ⟨a,support s a⟩
def book (s : State) (times : List Nat) := times.map (snapshot s)

variable {s : State} {E : List View} {times : List Nat} {a z i : Nat}

theorem exact_at (h : Valid s E) (hb : Bracketed s E i) :
    envelope s E i=(support s i).length := by
  have ht (C : Hue) : load s E C i=mass s C i := by
    obtain ⟨_,_,ha,hz,hd,hl,hr⟩ := hb C
    exact interpolate h ha hz hd hl hr
  rw [←part_lengths]
  exact congrArg total (funext ht)

theorem exact_window (h : Valid s E) (hb : ∀ i, a≤i → i<z → Bracketed s E i) :
    bill s E a z=area (fun t => (support s t).length) a z := by
  rw [←integrate]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have ht := List.mem_range.mp hi
  exact exact_at h (hb _ (by omega) (by omega))

theorem genuine (s : State) (a : Nat) : Sound s (snapshot s a) :=
  ⟨XorArea.nodup s a,fun _ hp => support_mem.mp hp⟩

theorem valid_book (s : State) (times : List Nat) : Valid s (book s times) := by
  intro e he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  exact genuine _ _

theorem complete (s : State) (ha : a∈times) (C : Hue) : Covers s (book s times) C a :=
  ⟨snapshot s a,List.mem_map.mpr ⟨a,ha,rfl⟩,rfl,fun {_} hp => hp⟩

theorem reconstruct (s : State) (ha : a∈times) (hz : z∈times)
    (hl : a≤i) (hr : i≤z) (hd : z≤a+4) :
    envelope s (book s times) i=(support s i).length :=
  exact_at (valid_book _ _) (fun C =>
    ⟨a,z,hl,hr,hd,complete s ha C,complete s hz C⟩)

theorem collected (s : State) (times : List Nat)
    (h : ∀ i, a≤i → i<z → ∃ u∈times, ∃ v∈times, u≤i ∧ i≤v ∧ v≤u+4) :
    bill s (book s times) a z=area (fun t => (support s t).length) a z := by
  apply exact_window (valid_book _ _)
  intro i hi hj C
  obtain ⟨u,hu,v,hv,hl,hr,hd⟩ := h i hi hj
  exact ⟨u,v,hl,hr,hd,complete s hu C,complete s hv C⟩

end
end LangtonsAnt.BlackCountBound.Sluice.RankUnion
