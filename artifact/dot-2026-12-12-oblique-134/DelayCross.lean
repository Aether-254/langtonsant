import DelayCharge

/-!
# A live crossing at every interior cut

A nonempty prefix strictly shorter than the full interval sees an
outward step. Its far endpoint contributes a short port or one of
the three delayed vertical ports. In particular two vertical-edge
counts spaced by two cannot vanish together.
-/
namespace LangtonsAnt.RankPorts.Delay

def stride (h : Bool) : Int := if h then 1 else 3

theorem Word.reaches (w : Word) (s : Bool) {i : Nat} (hi : i < w.P)
    (hf : (up w.q (outDir w.read i) == s) = false) :
    0 < (w.socket s (near s (w.label i) (outDir w.read i).horizontal)
      (outDir w.read i).horizontal).length := by
  rw [w.socket_step, List.length_map, w.axis_out]
  have he : (parity (w.label i) != parity (w.label i)) = false := by simp
  rw [he]
  apply List.length_pos_of_mem (a := w.clock i)
  apply List.mem_map.mpr
  refine ⟨w.event s i,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
  · exact List.mem_map_of_mem (w.ids_iff.mpr ⟨hi,rfl⟩)
  · simp [Word.event,hf]

namespace Window
variable {w : Word} (v : Window w)

theorem height_step (s : Bool) (i : Nat) :
    v.height s (i+1) = v.height s i +
      (if up w.q (outDir w.read i) == s then -stride (outDir w.read i).horizontal
       else stride (outDir w.read i).horizontal) := by
  have hs : wordPos w.read (i+1) = move (wordPos w.read i) (outDir w.read i) := rfl
  cases s <;> cases hq : w.q <;> cases hd : outDir w.read i <;>
    simp [height,Word.label,tilt,hs,hq,hd,up,stride,Direction.horizontal,move,alt] <;> omega

theorem height_end (s : Bool) : v.height s w.P = v.height s 0 := by
  have hf : wordPos w.read w.P = vector w.q := w.hd
  have hz : wordPos w.read 0 = (0,0) := rfl
  cases s <;> cases hq : w.q <;>
    simp [height,Word.label,tilt,hf,hz,vector,alt,hq]

theorem crossing (s : Bool) {d : Nat} (hd : 0 < d) (hw : d ≤ v.span) :
    ∃ i, i < w.P ∧ v.height s i < d ∧ (d : Int) ≤ v.height s (i+1) := by
  by_cases h : ∃ i, i < w.P ∧ v.height s i < d ∧ (d : Int) ≤ v.height s (i+1)
  · exact h
  have mono (i j : Nat) (hij : i ≤ j) (hj : j ≤ w.P) (ha : v.height s i < d) :
      v.height s j < d := by
    induction j with
    | zero => exact (show i = 0 by omega) ▸ ha
    | succ j ih =>
      by_cases h' : i = j+1
      · exact h' ▸ ha
      have hj' := ih (by omega) (by omega)
      by_cases hz : v.height s (j+1) < d
      · exact hz
      exact False.elim (h ⟨j,by omega,hj',by omega⟩)
  obtain ⟨i,hi,hti⟩ := v.upper
  obtain ⟨j,hj,htj⟩ := v.lower
  have hc := v.span_cast
  have he := v.height_end s
  cases s
  · have ha := mono j w.P (by omega) (by omega) (by simp [height,htj,hd])
    have hb := mono 0 i (by omega) (by omega) (by omega)
    simp [height,hti] at hb
    omega
  · have ha := mono i w.P (by omega) (by omega) (by simp [height,hti,hd])
    have hb := mono 0 j (by omega) (by omega) (by omega)
    simp [height,htj] at hb
    omega

theorem live (s : Bool) {d : Nat} (hd : 0 < d) (hw : d ≤ v.span) :
    0 < (v.front s d).long.length + (v.front s d).two.length := by
  have hb := v.balance s d
  obtain ⟨i,hi,h₁,h₂⟩ := v.crossing s hd hw
  rw [v.height_step] at h₂
  cases hf : up w.q (outDir w.read i) == s with
  | true =>
    rw [hf] at h₂
    cases hh : (outDir w.read i).horizontal <;> simp [hh,stride] at h₂ <;> omega
  | false =>
    have hr := w.reaches s hi hf
    rw [hf] at h₂
    cases hh : (outDir w.read i).horizontal
    · simp [hh,stride] at h₂
      rw [hh] at hr
      have he :
          near s (w.label i) false = v.layerAt s d ∨
          near s (w.label i) false = v.layerAt s d - sign s ∨
          near s (w.label i) false = v.layerAt s d - 2 * sign s := by
        cases s <;> simp [height,near,layerAt,dist,sign] at h₁ h₂ ⊢ <;> omega
      simp only [front,Word.queue] at hb ⊢
      rcases he with he|he|he <;> rw [he] at hr <;> omega
    · simp [hh,stride] at h₂
      rw [hh] at hr
      have he : near s (w.label i) true = v.layerAt s d := by
        cases s <;> simp [height,near,layerAt,dist,sign] at h₁ h₂ ⊢ <;> omega
      rw [he] at hr
      simp only [front,Word.queue] at hb ⊢
      omega

theorem separated (s : Bool) {d : Nat} (hd : d+3 ≤ v.span) :
    1 ≤ v.charge s d + v.charge s (d+2) := by
  have hl := v.live s (by omega : 0 < d+3) hd
  rw [front_two] at hl
  exact hl

def floorCost (n : Nat) : Nat := 2*(n/4) + (n%4 - 2)

theorem reserve (s : Bool) (d n : Nat) (hd : d+n ≤ v.span) :
    v.cost s d + floorCost n ≤ v.cost s (d+n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 4
    · have hc := v.cost_mono s (show d ≤ d+n by omega)
      by_cases h₃ : n = 3
      · subst n
        have hp := v.separated s hd
        rw [v.cost_step s (d+2), v.cost_step s (d+1), v.cost_step s d]
        unfold floorCost
        omega
      unfold floorCost
      omega
    obtain ⟨k, rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
    have hx := ih k (by omega) (by omega)
    have h₁ := v.separated s (d := d+k) (by omega)
    have h₂ := v.separated s (d := d+k+1) (by omega)
    rw [show d+(k+4) = d+k+4 by omega, v.cost_step s (d+k+3),
      v.cost_step s (d+k+2), v.cost_step s (d+k+1), v.cost_step s (d+k)]
    change 1 ≤ v.charge s (d+k+1) + v.charge s (d+k+3) at h₂
    unfold floorCost at hx ⊢
    omega

end Window
end LangtonsAnt.RankPorts.Delay
