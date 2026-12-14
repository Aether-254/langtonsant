import GulfHard
import RayFees

/-! # The complete list of three facing slots when both matched whites participate -/
namespace LangtonsAnt.RankPorts.Gulf
open TwoCellDiagonal OddTransit
open Ray (Roster)
open Triad (Rail rail)
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool}

private theorem bounce {i : Nat} (ht : t%2=1)
    (hi : i ∈ layerPhases P r t) (ci : r i=false) : alpha r i = beta r i := by
  have hh := (inDir_horizontal_iff r i).mpr ((mem_layerPhases.mp hi).2.symm ▸ ht)
  cases ed : inDir r i <;>
    simp [alpha,beta,ed,outDir,ci,turn,Direction.right,Direction.horizontal] at hh ⊢

def into (q : Roster P r t) (s a : Bool) := if s==a then q.down else q.up

private theorem trio (q : Roster P r t) (a : Bool)
    (he : (q.extra s).length=0) (hm : q.matched s=2) :
    ((layerPhases P r t).filter (fun i =>
      (if a then alpha r i else beta r i) == s)).Perm [into q s a,q.wu,q.wd] := by
  have h₀ := q.up_black
  have h₁ := q.down_black
  have h₂ := q.wu_white
  have h₃ := q.wd_white
  have hs := q.sep
  have nd : [into q s a,q.wu,q.wd].Nodup := by
    simp [into]
    split <;> grind
  apply (List.perm_ext_iff_of_nodup ((layerPhases_nodup _ _ _).filter _) nd).mpr
  intro i
  simp only [List.mem_filter,beq_iff_eq,List.mem_cons,List.not_mem_nil,or_false]
  obtain ⟨hu,hd⟩ := (q.both s).mp hm
  have hu' := (bounce q.odd q.wu_mem h₂).trans hu
  have hd' := (bounce q.odd q.wd_mem h₃).trans hd
  have key : ∀ i ∈ layerPhases P r t, (if a then alpha r i else beta r i)=s →
      i=q.up ∨ i=q.down ∨ i=q.wu ∨ i=q.wd := by
    intro i hi hb
    have hw := q.touch hi (b:=s) (by split at hb <;> grind)
    simpa [List.length_eq_zero_iff.mp he] using hw
  constructor
  · rintro ⟨hi,hb⟩
    rcases key i hi hb with e|e|e|e
    · subst i;cases a <;> cases s <;> simp [into,q.up_alpha,q.up_beta] at hb ⊢
    · subst i;cases a <;> cases s <;> simp [into,q.down_alpha,q.down_beta] at hb ⊢
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  · rintro (e|e|e)
    · subst i
      cases s <;> cases a <;> simp [into,q.up_mem,q.down_mem,
        q.up_alpha,q.up_beta,q.down_alpha,q.down_beta]
    · exact e.symm ▸ ⟨q.wu_mem,by simp [hu',hu]⟩
    · exact e.symm ▸ ⟨q.wd_mem,by simp [hd',hd]⟩

theorem tally (w : Vault.Word) (q : Roster w.P w.read t) (a : Bool) (l : Rail)
    (he : (q.extra s).length=0) (hm : q.matched s=2) :
    (w.pins s t a l).length =
      [into q s a,q.wu,q.wd].countP (fun i => rail w.anchor (wordPos w.read i) == l) := by
  rw [lane_count,←List.Perm.countP_eq _ (trio q a he hm),List.countP_filter]
  apply List.countP_congr
  intro i _
  rw [Bool.and_comm]

end LangtonsAnt.RankPorts.Gulf
