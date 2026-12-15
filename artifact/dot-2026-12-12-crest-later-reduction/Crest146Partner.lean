import Crest146Comparison
import Crest146Projection

namespace LangtonsAnt.RankPorts.Vault.Full146
open Packed
open Triad (Whole146)
set_option maxHeartbeats 12000000

structure Aligned (w : Whole146) (v : Word) : Prop where
  p : w.P=v.P
  read : w.read=v.read
  anchor : w.anchor=v.anchor

namespace Aligned
variable {w : Whole146} {v : Word} (h : Aligned w v)
include h

theorem span_eq : w.span=v.span := by
  simp [Whole146.span,Word.span,h.p,h.read]

theorem cover_shape {n : Nat} (hn : 0<n) (hn' : n≤7) (hW : n≤v.span)
    (hcap : v.mass true n≤Triad.cutoff n) :
    Triad.marked Triad.chart n (v.cost true n false) (v.cost true n true)
      (Triad.shape (w.front true n)) = true := by
  have hw : (n : Int)≤layerWidth v.P v.read := by
    have hs := v.span_cast
    unfold layerWidth
    omega
  obtain ⟨t,hp,hr,hs,hd⟩ := Vault.choose v.ok v.drift true n hw
  let u : Word := {t with anchor := w.anchor}
  have he : u.P=v.P := hp
  have hf : u.read=v.read := hr
  have hu : (true = u.side) := hs.symm
  have ht : n=u.depth := hd.symm
  have hc (p : Bool) : u.cost true n p=v.cost true n p := by
    simp only [Word.cost,Word.height,Word.heads,heightAt,he,hf]
  have hg : u.mass true n = v.mass true n := by
    simp only [Word.mass,hc]
  have hx := ((Vault.cover u hu ht hn hn').2 (by omega : u.mass true n≤Triad.cutoff n))
  rw [hc,hc] at hx
  rw [w.front_shape_eq u (h.p.trans he.symm) (h.read.trans hf.symm) rfl]
  exact hx

end Aligned

def partner16 (e o d : Nat) (x : Triad.Shape) : Bool :=
  let n := 16-d
  decide (Triad.cutoff n < e+o) ||
    (Triad.chart (Triad.reverseKey n e o x)).any
      (fun a => decide (a.1≤e+o) && Triad.compatible (odd d) x a.2)

theorem partner16_ok {w : Whole146} {v : Word} (h : Aligned w v)
    (hp : v.P=146) (hw : w.span=16)
    {d : Nat} (hd : 0<d) (hd' : d≤10) :
    partner16 (38-v.cost false d true) (35-v.cost false d false)
      d (Triad.shape (w.front false d)) = true := by
  let n := 16-d
  have hs := h.span_eq
  have hn : d+n=v.span := by dsimp [n];omega
  have hc := v.cost_split false hn false
  have hd'' := v.cost_split false hn true
  simp only [hp,Bool.not_false,Bool.not_true] at hc hd''
  change v.cost false d false+v.cost true n true=35 at hc
  change v.cost false d true+v.cost true n false=38 at hd''
  have he : 38-v.cost false d true=v.cost true n false := by omega
  have ho : 35-v.cost false d false=v.cost true n true := by omega
  rw [he,ho]
  unfold partner16
  change (decide (Triad.cutoff n < v.mass true n) ||
    (Triad.chart (Triad.reverseKey n (v.cost true n false) (v.cost true n true)
        (Triad.shape (w.front false d)))).any _) = true
  apply Bool.or_eq_true_iff.mpr
  by_cases hcheap : v.mass true n≤Triad.cutoff n
  · right
    have h7 : n≤7 := by
      by_cases he : n≤7
      · exact he
      exfalso
      have hU := Short138.upper_mass v (n:=n) (by omega) (by omega)
      simp [Triad.cutoff,show ¬n≤4 by omega,show n≠5 by omega,show n≠6 by omega] at hcheap
      unfold Short138.upperFloor at hU
      omega
    have hmark := h.cover_shape (n:=n) (by omega) h7 (by omega) hcheap
    have hrow := w.strip_legal false d
    have heq : Triad.ports false (w.strip false d)=w.front true n := by
      exact w.opposite_front false (by omega)
    have hM := Triad.compatible_ok hrow
    change Triad.compatible (odd d) (Triad.shape (w.front false d))
      (Triad.shape (Triad.ports false (w.strip false d)))=true at hM
    rw [heq] at hM
    have hkey := Triad.reverseKey_eq (n:=n) (e:=v.cost true n false)
      (o:=v.cost true n true) (δ:=0) hM
    simp only [Nat.add_zero] at hkey
    rw [hkey]
    obtain ⟨a,ha,hval⟩ := List.any_eq_true.mp hmark
    have hvals := Bool.and_eq_true_iff.mp hval
    have hy : a.2=Triad.shape (w.front true n) := of_decide_eq_true hvals.2
    exact List.any_eq_true.mpr ⟨a,ha,Bool.and_eq_true_iff.mpr
      ⟨hvals.1,hy.symm ▸ hM⟩⟩
  · exact .inl (decide_eq_true (by omega))

#print axioms Aligned.cover_shape
#print axioms partner16_ok
end LangtonsAnt.RankPorts.Vault.Full146
