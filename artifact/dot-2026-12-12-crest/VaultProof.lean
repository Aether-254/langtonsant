import VaultShape

/-!
# An actual strip always supplies a step accepted by the symbolic scanner

The common step only assumes the selected crossing fits its cap and the
destination signature meets the appropriate upper/lower objective.
-/
namespace LangtonsAnt.RankPorts.Vault
open Packed

def Word.ticket (w : Word) (s : Bool) (d : Nat) : Triad.Mark :=
  ⟨w.cost s d false, w.cost s d true, Triad.shape (w.front s d)⟩

structure Fits (w : Word) (s : Bool) (c : Triad.Cursor) : Prop where
  model : Triad.Models c.f (w.front s c.d)
  even : c.e = w.cost s c.d false
  oddCost : c.o = w.cost s c.d true

theorem fits_start (w : Word) (s : Bool) : Fits w s Triad.start := by
  refine ⟨?_,(w.cost_zero s false).symm,(w.cost_zero s true).symm⟩
  change Triad.Models Triad.empty (w.front s 0)
  rw [w.front_zero]
  exact Triad.empty_models

namespace Fits
variable {w : Word} {s : Bool} {c : Triad.Cursor} {ts : List Int} {r : Triad.Proposal}

theorem spent (h : Fits w s c) : c.e+c.o = w.mass s c.d := by
  rw [h.even,h.oddCost];rfl

theorem charge (h : Fits w s c) (hp : Triad.Placed ts r (w.strip s c.d)) :
    c.charge (r .red).length (r .blue).length (r .gold).length = w.cross s c.d := by
  have he : Triad.flow c.f true = Triad.flow (Triad.ports true (w.strip s c.d)) true := by
    simp only [Triad.flow, h.model.lengths, Word.front]
  rw [Triad.Cursor.charge, he, (hp.lanesEq .red).size, (hp.lanesEq .blue).size,
    (hp.lanesEq .gold).size, ← Triad.flow_sum _ true, w.far_flow]
  omega

theorem mark (h : Fits w s c) (hp : Triad.Placed ts r (w.strip s c.d)) :
    c.mark s (r .red).length (r .blue).length (r .gold).length = w.ticket s (c.d+1) := by
  have he := hp.next_shape h.model s (odd c.d)
  simp only [Triad.Cursor.mark,h.charge hp,he,h.even,h.oddCost,Word.ticket,Word.cost_step,
    w.front_shape s c.d]
  cases odd c.d <;> rfl

theorem ordered (hp : Triad.Placed ts r (w.strip s c.d)) (hk : w.Canonical s) (hd : c.d = 0) :
    (r .red).length ≤ (r .blue).length ∧ (r .blue).length ≤ (r .gold).length := by
  rw [(hp.lanesEq .red).size,(hp.lanesEq .blue).size,(hp.lanesEq .gold).size,hd]
  exact hk.2

def Goal (q : Triad.Query) (d : Nat) (t : Triad.Mark) : Bool :=
  if q.s then !t.good q.a d || t.later d else t.bottom q.a d

theorem step {q : Triad.Query} {n : Nat} (h : Fits w q.s c) (hw : w.Trimmed)
    (hk : w.Canonical q.s) (hd : c.d < w.depth) (hv : q.verify (n+1) c = true)
    (hc : w.cross q.s c.d ≤ q.cap c)
    (ht : Goal q (c.d+1) (w.ticket q.s (c.d+1)) = true) :
    (q.s = true → (w.ticket q.s (c.d+1)).good q.a (c.d+1) = true) ∧
      (c.d+1 < w.depth → ∃ b, b.d = c.d+1 ∧ Fits w q.s b ∧ q.verify n b = true) := by
  have hd' := w.depth_le
  have hf : Triad.Models c.f (Triad.ports true (w.strip q.s c.d)) := h.model
  obtain ⟨x,hx,y,hy,z,hz,ts,hp⟩ := Triad.proposals hf (w.strip_legal hw hk.1 hd)
    (w.strip_small hw hk.1 hd) (cap:=q.cap c) (fun a => by rw [w.far_flow]; exact hc)
  have hcharge : c.charge x.length y.length z.length = w.cross q.s c.d := h.charge hp
  have hmark : c.mark q.s x.length y.length z.length = w.ticket q.s (c.d+1) :=
    h.mark hp
  have hbasic : q.basic c x.length y.length z.length = true := by
    simp only [Triad.Query.basic,hcharge,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne]
    refine ⟨⟨w.cross_pos q.s (by omega),hc⟩,?_⟩
    by_cases h0 : c.d = 0
    · exact .inr (ordered hp hk h0)
    · exact .inl h0
  have hallow : q.allow c x.length y.length z.length = true := by
    simp only [Triad.Query.allow,hmark,hbasic,Bool.true_and]
    exact ht
  have hm : Model (Triad.times (w.strip q.s c.d)) (Triad.matrix (x,y,z)) := Bulk.close_ok hp.raw_ok
  obtain ⟨hg,hv'⟩ := Triad.Query.take hv hx hy hz hallow hm.consistent_eq
  rw [hmark] at hg
  refine ⟨hg,fun hh => ⟨_,rfl,?_,hv'⟩⟩
  refine ⟨?_,congrArg Triad.Mark.e hmark,congrArg Triad.Mark.o hmark⟩
  change Triad.Models (Triad.project q.s (odd c.d) (Triad.three x y z) (Triad.matrix (x,y,z))) (w.front q.s (c.d+1))
  rw [w.front_step hk.1 hh]
  exact hp.project_ok hm q.s (odd c.d)

end Fits
end LangtonsAnt.RankPorts.Vault
