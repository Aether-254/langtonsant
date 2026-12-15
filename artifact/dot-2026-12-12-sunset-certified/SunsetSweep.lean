import DuskProbe

/-!
# Adaptive two-cut lookahead on a projected wall

The choice of probe can depend on the current cursor. Each probe
only needs to bound some still-ahead cut window, not necessarily
the entire remaining search. Admissibility is required only on
actual charges, never supplied by the enumerator.
-/
namespace LangtonsAnt.RankPorts.TwinWall
open Packed ChartWork

structure Sweep where
  side : Bool
  depth : Nat
  quota : Cursor → Nat × Nat

namespace Sweep
variable (g : Sweep)

def probe (c : Cursor) : Probe := ⟨g.side,(g.quota c).1,(g.quota c).2⟩

abbrev query := WideSight.Query.mk g.side true

def spec : Spec :=
  ⟨fun c => (g.probe c).options c,fun c z =>
    (Bulk.guardedClose (raw (two z.1 z.2))).map (g.query.advance c z),fun _ => true⟩

def work := Work.root g.spec (g.depth-1)

def Admissible (w : Word) :=
  ∀ c : Cursor, c.depth < w.depth →
    c.even = w.cost g.side c.depth false → c.oddCost = w.cost g.side c.depth true →
    c.depth < (g.probe c).depth ∧ (g.probe c).depth ≤ w.depth ∧
    w.mass g.side (g.probe c).depth ≤ (g.probe c).cap

variable {g} {w : Word} {f : Bool}

theorem reject (ht : w.Projectable) (hH : w.horizon = WideSight.horizon)
    (hs : g.side = w.side) (heq : g.depth = w.depth) (hk : Ordered w f g.side)
    (hc : g.Admissible w) {c : Cursor} {n : Nat}
    (h : Tracks w f g.side c) (hn : c.depth+n = g.depth)
    (hv : g.spec.verify n c = true) : False := by
  induction n generalizing c with
  | zero => contradiction
  | succ n ih =>
    have hw := w.depth_le
    have hd : c.depth < w.depth := by omega
    obtain ⟨he,ho,hf⟩ := h
    let q := g.probe c
    have hab : c.depth < q.depth ∧ q.depth ≤ w.depth ∧ w.mass g.side q.depth ≤ q.cap :=
      hc c hd he ho
    have hfc : Models c.front (ports true (w.view f g.side c.depth)) := by
      rw [w.face_eq] at hf; exact hf
    have hbudget : w.cross g.side c.depth ≤ q.room c := by
      have hh := w.gap_ok g.side (d:=c.depth+1) (n:=q.depth) (by omega) (by omega)
      rw [Word.mass_step,Word.mass] at hh
      unfold Probe.room
      omega
    obtain ⟨a,ha,b,hb,ts,hm⟩ := proposals hfc (w.project_view_legal ht f g.side c.depth hs hd)
      (w.project_view_small ht f g.side c.depth) (cap:=q.room c)
      (fun i => by rw [w.view_flow];exact hbudget)
    let j := c.charge a.length b.length
    have hj : j = w.cross g.side c.depth := by
      have hz := hm.size_flow hfc
      rw [w.view_flow] at hz
      change a.length+b.length=flow c.front true+w.cross g.side c.depth at hz
      unfold j Cursor.charge
      omega
    have hu : q.allow c a.length b.length = true := by
      simp only [Probe.allow,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne]
      change ((0 < j ∧ j ≤ q.room c) ∧ _) ∧
        c.even+c.oddCost+j + _ ≤ q.cap
      refine ⟨⟨⟨hj.symm ▸ w.cross_pos g.side (by omega : c.depth < w.span),hj.symm ▸ hbudget⟩,
        ?_⟩,?_⟩
      · by_cases h₀ : c.depth = 0
        · right
          have e₀ : a.length = (w.view f g.side c.depth false).length := (hm.lanesEq false).size
          have e₁ : b.length = (w.view f g.side c.depth true).length := (hm.lanesEq true).size
          rw [e₀,e₁,h₀]
          exact hk
        · exact .inl h₀
      · have hneed := w.project_reserve_ok ht f g.side (c.depth+1) q.depth hs (by omega) (by omega)
        rw [w.face_shape,WideBand.shape_send,← hm.next_shape hfc,Word.mass_step,Word.mass] at hneed
        change w.cost g.side c.depth false + w.cost g.side c.depth true +
          w.cross g.side c.depth +
          reserve (c.depth+1) q.depth (nextShape c.front a.length b.length (odd c.depth))
          ≤ w.mass g.side q.depth at hneed
        omega
    have mem : (a,b) ∈ (g.probe c).options c := q.mem_options ha hb hu
    rw [Spec.verify,List.all_eq_true] at hv
    have hchoose := hv (a,b) mem
    simp only [Spec.check,spec,Bulk.guardedClose_eq_on_model hm.raw_ok,Option.map_some,
      Bool.true_and] at hchoose
    let c' := g.query.advance c (a,b) (Bulk.close (raw (two a b)))
    have hnext : g.spec.verify n c'=true := hchoose
    by_cases hn0 : n=0
    · rw [hn0,Spec.verify] at hnext
      contradiction
    have hd' : c'.depth = c.depth+1 := rfl
    apply ih (c:=c') _ (by omega) hnext
    unfold Tracks
    rw [hd']
    constructor
    · change c.e j = _
      rw [Cursor.e,hj,he,Word.cost_step]
      cases odd c.depth <;> rfl
    constructor
    · change c.o j = _
      rw [Cursor.o,hj,ho,Word.cost_step]
    · rw [w.face_step f g.side c.depth hs (by omega),hH]
      exact WideSight.horizon.push_ok hm (Bulk.close_ok hm.raw_ok) g.side (odd c.depth)

theorem excluded (hv : g.work.good)
    (hH : w.horizon = WideSight.horizon) (hs : g.side = w.side) (heq : g.depth = w.depth)
    (ht : w.Projectable) (hd : 0 < g.depth) (hc : g.Admissible w) : False := by
  obtain ⟨f,hf⟩ := w.view_order g.side
  have ho : Ordered w f g.side := hf
  have hdone := Work.accept hv
  change g.spec.verify (g.depth-1+1) start = true at hdone
  rw [show g.depth-1+1=g.depth by omega] at hdone
  exact reject ht hH hs heq ho hc (tracks_start w f g.side) (Nat.zero_add g.depth) hdone

end Sweep
end LangtonsAnt.RankPorts.TwinWall
