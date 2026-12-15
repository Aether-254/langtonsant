import CrestUntimedRow
import VaultCover
import Crest138Comparison

/-! The last retained timed row can be followed by a row that is
checked only for its port counts and compatibility with the top chart. -/
namespace LangtonsAnt.RankPorts.Vault.Untimed
open Packed
set_option maxHeartbeats 12000000

def topFits (n e o : Nat) (p : Bool) (x : Triad.Shape) : Bool :=
  decide (Triad.lower n ≤ e+o) &&
    (decide (Triad.cutoff n < e+o) ||
      (Triad.chart (Triad.reverseKey n e o x)).any
        (fun a => decide (a.1≤e+o) && Triad.compatible p x a.2))

theorem Word.coverAt (w : Vault.Word) {n : Nat}
    (hn : 0<n) (h7 : n≤7) (hw : n≤w.span) :
    Triad.lower n≤w.mass true n ∧ (w.mass true n≤Triad.cutoff n →
      Triad.marked Triad.chart n (w.cost true n false) (w.cost true n true)
        (Triad.shape (w.front true n))=true) := by
  have wN : (n : Int)≤layerWidth w.P w.read := by
    have hc := w.span_cast
    unfold layerWidth
    omega
  obtain ⟨t,hp,hr,hs,hd⟩ := Vault.choose w.ok w.drift true n wN
  let u : Vault.Word := {t with anchor := w.anchor}
  have he : u.P=w.P := hp
  have hf : u.read=w.read := hr
  have hc (p : Bool) : u.cost true n p=w.cost true n p := by
    simp only [Vault.Word.cost,Vault.Word.height,Vault.Word.heads,Vault.heightAt,he,hf]
  have hm : u.mass true n=w.mass true n := by simp only [Vault.Word.mass,hc]
  have hfront : Triad.shape (u.front true n)=Triad.shape (w.front true n) := by
    simp only [Triad.shape,Vault.Word.front,Vault.Word.strip,Vault.Word.port_slot,
      Vault.Word.layerAt,he,hf]
    rfl
  rw [←hm,←hc,←hc,←hfront]
  exact Vault.cover u hs.symm hd.symm hn h7

theorem Word.topFits_ok (w : Vault.Word) {n d : Nat} (hn : 0<n) (h7 : n≤7)
    (hs : d+n=w.span) :
    topFits n (Vault.Word.money w.P false true-w.cost false d true)
      (Vault.Word.money w.P false false-w.cost false d false)
      (odd d) (Triad.shape (w.front false d)) = true := by
  have h₀ := w.cost_split false hs true
  have h₁ := w.cost_split false hs false
  simp only [Bool.not_false,Bool.not_true] at h₀ h₁
  have h₀' : Vault.Word.money w.P false true-w.cost false d true=w.cost true n false := by omega
  have h₁' : Vault.Word.money w.P false false-w.cost false d false=w.cost true n true := by omega
  rw [h₀',h₁',topFits]
  obtain ⟨hfloor,hcov⟩ := Word.coverAt w hn h7 (by omega)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true hfloor,?_⟩
  by_cases hm : w.mass true n≤Triad.cutoff n
  · apply Bool.or_eq_true_iff.mpr
    right
    have hm' := hcov hm
    have hc := w.compatible_untimed false d
    change Triad.compatible (odd d) (Triad.shape (w.front false d))
      (Triad.shape (Triad.ports false (w.strip false d)))=true at hc
    rw [w.opposite_front false hs] at hc
    have hkey := Triad.reverseKey_eq
      (n:=n) (e:=w.cost true n false) (o:=w.cost true n true) (δ:=0) hc
    simp only [Nat.add_zero] at hkey
    rw [hkey]
    obtain ⟨a,ha,ht⟩ := List.any_eq_true.mp hm'
    have hy := Bool.and_eq_true_iff.mp ht
    have ha' : a.2=Triad.shape (w.front true n) := of_decide_eq_true hy.2
    exact List.any_eq_true.mpr ⟨a,ha,Bool.and_eq_true_iff.mpr ⟨hy.1,ha'.symm ▸ hc⟩⟩
  · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (by omega : Triad.cutoff n<w.mass true n)))

#print axioms Word.coverAt
#print axioms Word.topFits_ok
end LangtonsAnt.RankPorts.Vault.Untimed
