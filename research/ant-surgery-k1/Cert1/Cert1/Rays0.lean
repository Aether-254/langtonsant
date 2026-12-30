import Cert1.Common

set_option autoImplicit false
set_option maxHeartbeats 0

namespace Cert1.Rays0
open AntSurgery AntSurgery.Grid Cert1

def rec1 : Grid.Record := ⟨39, 53, 48, ⟨12840, 56, 2⟩⟩
theorem one_1 : Grid.one rec1 4 42 = true := by decide +kernel
theorem zone_1 : zoneAndClear rec1 4 42 = true := by decide +kernel
theorem settled_1 : (cleanNode (-35, -11)).Settled (.reasons (fun _ => ⟨rec1.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec1 4 42 = (-35, -11) := by decide
  rw [← hp]
  exact clean_node_settled one_1 zone_1 (by decide)

def zoneAndClearBelow (R : Grid.Record) (qx qy : Nat) : Bool :=
  let g0 := flipped 0 (digit qx qy)
  zoneLoop R.x0 R.y0 R.finish.time (R.finish.time + 106) 0 R.x0 R.y0 0 g0 0 0 0 &&
  far (fun _ _ => true) R.finish.time (fun x y d g => clearLoop R.x0 R.y0 1 104 x y d g) R.x0 R.y0 0 g0

theorem clean_node_settled_below {R : Grid.Record} {qx qy : Nat}
    (hone : Grid.one R qx qy = true)
    (hzc : zoneAndClearBelow R qx qy = true)
    (hhigh : 31 ≤ along (-1) (-1) (placed R qx qy))
    (hh0 : R.finish.heading = 0) :
    (cleanNode (placed R qx qy)).Settled (.reasons (fun _ => ⟨R.finish, 0⟩) (fun _ => 0) 0) := by
  have hvalid : R.finish.Valid [placed R qx qy] := one_sound R qx qy hone
  have hqx : qx < 192 := by
    simp only [Grid.one, Bool.and_eq_true, decide_eq_true_eq] at hone
    exact hone.1.1
  have hinit : Shows R.x0 R.y0 R.x0 R.y0 0 (flipped 0 (digit qx qy)) (start [placed R qx qy]) :=
    one_mark R qx qy hqx
  unfold zoneAndClearBelow at hzc
  simp only [Bool.and_eq_true] at hzc
  have hvisits := zoneLoop_sound (a := start [placed R qx qy]) (t := 0) (win := 0) (sp := 0) (sn := 0)
    hinit (fun _ _ h => by omega) (fun _ h => by omega) (fun _ h => by omega) hzc.1
  obtain ⟨_, x', y', d', g', hshows', hcl⟩ :=
    far_walk (fun _ _ => true) (fun _ => True) (fun _ _ _ => trivial) _ R.finish.time R.x0 R.y0 0
      (flipped 0 (digit qx qy)) (start [placed R qx qy]) hinit hzc.2
  have hcl_all : ∀ i, i < 104 → along (-1) (-1) (run i (run R.finish.time (start [placed R qx qy]))).pos < 26 := by
    intro i hi; simpa using clearLoop_sound hshows' hcl i hi
  have hclear26 : R.finish.Clear [placed R qx qy] 0 (-1) (-1) 26 := by
    unfold Finish.Clear; rw [hh0]
    refine Or.inl ⟨by decide, fun i hi => ?_⟩
    have ha : R.finish.atStep [placed R qx qy] (0 + i) = (run i (run R.finish.time (start [placed R qx qy]))).pos := by
      unfold Finish.atStep; rw [Nat.zero_add, Walk.run_add]
    rw [ha]; exact hcl_all i hi
  have hclear31 : R.finish.Clear [placed R qx qy] 0 (-1) (-1) 31 := by
    unfold Finish.Clear; rw [hh0]
    refine Or.inl ⟨by decide, fun i hi => ?_⟩
    have ha : R.finish.atStep [placed R qx qy] (0 + i) = (run i (run R.finish.time (start [placed R qx qy]))).pos := by
      unfold Finish.atStep; rw [Nat.zero_add, Walk.run_add]
    rw [ha]; have := hcl_all i hi; omega
  have hoff : along (-1) (-1) (run (R.finish.time + 0) (start [placed R qx qy])).pos < 26 ∨
      30 < along (-1) (-1) (run (R.finish.time + 0) (start [placed R qx qy])).pos := by
    have h0 := hcl_all 0 (by omega)
    simp only [run, Nat.add_zero] at h0 ⊢
    exact Or.inl h0
  refine ⟨⟨by simp [cleanNode], ?_⟩, ?_⟩
  · intro g hg
    have : g = cleanSpan := by simpa [cleanNode] using hg
    subst this
    refine ⟨by decide, ?_, ?_⟩
    · intro y hy
      have : y = placed R qx qy := by simpa [cleanNode] using hy
      subst this; simp [cleanSpan]; omega
    · intro d hd
      have hd0 : d = 0 := by have h1 := hd.1.2; have h2 := hd.2; simp [cleanSpan] at h1; omega
      subst hd0; simp [cleanSpan, Span.gap, Span.width]
  · intro a b hk
    have ha : a = [] := List.eq_nil_of_length_eq_zero hk.sizes.1
    subst ha
    rcases b with _ | ⟨d, bs⟩
    · have := hk.sizes.2; simp [cleanNode] at this
    · have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by
        have hlen := hk.sizes.2; simp only [cleanNode, List.length_cons, List.length_nil] at hlen; omega)
      subst hbs
      have hd0 : d = 0 := by
        have hk0 := hk.rest (cleanSpan, d) (by simp [cleanNode])
        have h1 := hk0.1.2; have h2 := hk0.2; simp [cleanSpan] at h1; omega
      subst hd0
      refine ⟨?_, by simp [cleanNode, Node.frees], by simp [cleanNode, Node.frees],
              by simp [cleanNode, Node.frees], ?_, by simp [cleanNode, Node.others]⟩
      · intro l hl hor
        rcases hor with rfl | ⟨c, hc, _⟩
        · simpa [cleanNode] using hvalid
        · simp [cleanNode, Node.frees] at hc
      · intro g hg
        have : g = cleanSpan.gap 0 := by simpa [cleanNode, Node.others] using hg
        subst this
        refine ⟨⟨Or.inr rfl, Or.inr rfl⟩, by decide, by decide, by decide, by decide, ?_, ?_⟩
        · intro y hy
          have : y = placed R qx qy := by simpa [cleanNode] using hy
          subst this; simp [cleanSpan, Span.gap, Span.width, Gap.On]; omega
        · refine ⟨?_, hclear26, hclear31, hoff⟩
          intro n hn hlo hhi
          have hn' : n < R.finish.time := by simpa [Halt.last] using hn
          exact hvisits n (by omega) (by show n + 105 < 0 + (R.finish.time + 106); omega) hn' hlo hhi

def rec7 : Grid.Record := ⟨94, 75, 82, ⟨73592, 46, 0⟩⟩
theorem one_7 : Grid.one rec7 41 41 = true := by decide +kernel
theorem zone_7 : zoneAndClearBelow rec7 41 41 = true := by decide +kernel
theorem settled_7 : (cleanNode (-53, -34)).Settled (.reasons (fun _ => ⟨rec7.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec7 41 41 = (-53, -34) := by decide
  rw [← hp]
  exact clean_node_settled_below one_7 zone_7 (by decide) rfl

def rec8 : Grid.Record := ⟨62, 37, 83, ⟨14867, 6, 3⟩⟩
theorem one_8 : Grid.one rec8 24 19 = true := by decide +kernel
theorem zone_8 : zoneAndClear rec8 24 19 = true := by decide +kernel
theorem settled_8 : (cleanNode (-38, -18)).Settled (.reasons (fun _ => ⟨rec8.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec8 24 19 = (-38, -18) := by decide
  rw [← hp]
  exact clean_node_settled one_8 zone_8 (by decide)

def rec9 : Grid.Record := ⟨44, 23, 51, ⟨11055, 6, 3⟩⟩
theorem one_9 : Grid.one rec9 13 10 = true := by decide +kernel
theorem zone_9 : zoneAndClear rec9 13 10 = true := by decide +kernel
theorem settled_9 : (cleanNode (-31, -13)).Settled (.reasons (fun _ => ⟨rec9.finish, 0⟩) (fun _ => 0) 0) := by
  have hp : placed rec9 13 10 = (-31, -13) := by decide
  rw [← hp]
  exact clean_node_settled one_9 zone_9 (by decide)

end Cert1.Rays0
