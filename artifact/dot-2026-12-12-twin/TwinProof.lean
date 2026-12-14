import TwinSearch

/-!
# Every selected branch occurs in the search

A model is extended to a new front only strictly inside the local
prefix. The incidence formula for the last front needs counts alone.
-/
namespace LangtonsAnt.RankPorts.TwinWall
open Packed ChartWork

def Ordered (w : Word) (f s : Bool) :=
  (w.view f s 0 false).length ≤ (w.view f s 0 true).length

def Tracks (w : Word) (f s : Bool) (c : Cursor) :=
  c.even = w.cost s c.depth false ∧ c.oddCost = w.cost s c.depth true ∧
    Models c.front (w.face f s c.depth)

theorem tracks_start (w : Word) (f s : Bool) : Tracks w f s start := by
  simp only [Tracks,start,w.cost_zero,w.face_zero]
  exact ⟨trivial,trivial,empty_models⟩

namespace Probe
variable {w : Word} {f : Bool} {q : Probe}

theorem reject (ht : w.Trimmed) (hH : w.horizon = WideSight.horizon)
    (hs : q.side = w.side) (heq : q.depth = w.depth) (hk : Ordered w f q.side)
    (hc : w.mass q.side q.depth ≤ q.cap) {c : Cursor} {n : Nat}
    (h : Tracks w f q.side c) (hn : c.depth+n = q.depth)
    (hv : q.spec.verify n c = true) : False := by
  induction n generalizing c with
  | zero => contradiction
  | succ n ih =>
    have hw := w.depth_le
    have hd : c.depth < w.depth := by omega
    obtain ⟨he,ho,hf⟩ := h
    have hfc : Models c.front (ports true (w.view f q.side c.depth)) := by
      rw [w.face_eq] at hf; exact hf
    have hbudget : w.cross q.side c.depth ≤ q.room c := by
      have hh := w.gap_ok q.side (d:=c.depth+1) (n:=q.depth) (by omega) (by omega)
      rw [Word.mass_step,Word.mass] at hh
      unfold room
      omega
    obtain ⟨a,ha,b,hb,ts,hm⟩ := proposals hfc (w.view_legal ht f q.side c.depth hs hd)
      (w.view_small ht f q.side c.depth) (cap:=q.room c)
      (fun i => by rw [w.view_flow];exact hbudget)
    let j := c.charge a.length b.length
    have hj : j = w.cross q.side c.depth := by
      have hz := hm.size_flow hfc
      rw [w.view_flow] at hz
      change a.length+b.length=flow c.front true+w.cross q.side c.depth at hz
      unfold j Cursor.charge
      omega
    have hu : q.allow c a.length b.length = true := by
      simp only [Probe.allow,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne]
      change ((0 < j ∧ j ≤ q.room c) ∧ _) ∧
        c.even+c.oddCost+j + _ ≤ q.cap
      refine ⟨⟨⟨hj.symm ▸ w.cross_pos q.side (by omega : c.depth < w.span),hj.symm ▸ hbudget⟩,
        ?_⟩,?_⟩
      · by_cases h₀ : c.depth = 0
        · right
          have e₀ : a.length = (w.view f q.side c.depth false).length := (hm.lanesEq false).size
          have e₁ : b.length = (w.view f q.side c.depth true).length := (hm.lanesEq true).size
          rw [e₀,e₁,h₀]
          exact hk
        · exact .inl h₀
      · have hneed := w.reserve_ok ht f q.side (c.depth+1) q.depth hs (by omega) (by omega)
        rw [w.face_shape,WideBand.shape_send,← hm.next_shape hfc,Word.mass_step,Word.mass] at hneed
        change w.cost q.side c.depth false + w.cost q.side c.depth true +
          w.cross q.side c.depth +
          reserve (c.depth+1) q.depth (nextShape c.front a.length b.length (odd c.depth))
          ≤ w.mass q.side q.depth at hneed
        omega
    have mem := q.mem_options ha hb hu
    rw [Spec.verify,List.all_eq_true] at hv
    have hchoose := hv (a,b) mem
    simp only [Spec.check,Probe.spec,Bulk.guardedClose_eq_on_model hm.raw_ok,Option.map_some,
      Bool.true_and] at hchoose
    let c' := q.query.advance c (a,b) (Bulk.close (raw (two a b)))
    have hnext : q.spec.verify n c'=true := hchoose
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
    · rw [w.face_step f q.side c.depth hs (by omega),hH]
      exact WideSight.horizon.push_ok hm (Bulk.close_ok hm.raw_ok) q.side (odd c.depth)

theorem excluded (hv : q.work.good)
    (hH : w.horizon = WideSight.horizon) (hs : q.side = w.side) (heq : q.depth = w.depth)
    (ht : w.Trimmed) (hd : 0 < q.depth) :
    q.cap < w.mass q.side q.depth := by
  obtain ⟨f,hf⟩ := w.view_order q.side
  have ho : Ordered w f q.side := hf
  have hdone := Work.accept hv
  change q.spec.verify (q.depth-1+1) start = true at hdone
  rw [show q.depth-1+1=q.depth by omega] at hdone
  by_cases h : w.mass q.side q.depth ≤ q.cap
  · exact False.elim (reject ht hH hs heq ho h (tracks_start w f q.side) (Nat.zero_add q.depth) hdone)
  · omega

end Probe
end LangtonsAnt.RankPorts.TwinWall
