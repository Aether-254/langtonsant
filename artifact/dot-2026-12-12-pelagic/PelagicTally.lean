import PelagicShift

/-! # Exact inputs and outputs of a crowded cut -/
namespace LangtonsAnt.OddTransit.Pelagic
open TwoCellDiagonal Light Current
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool}

private theorem bounce {i : Nat} (ht : t%2=1)
    (hi : i ∈ layerPhases P r t) (ci : r i=false) : alpha r i = beta r i := by
  have hh := (inDir_horizontal_iff r i).mpr ((mem_layerPhases.mp hi).2.symm ▸ ht)
  cases ed : inDir r i <;>
    simp [alpha,beta,ed,outDir,ci,turn,Direction.right,Direction.horizontal] at hh ⊢

private def into (q : Roster P r t) (s a : Bool) := if s==a then q.down else q.up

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


def lead (q : Roster P r t) (s : Bool) := if s then q.up else q.down

def pos (q : Roster P r t) (s : Bool) := Light.lane P r (lead q s)

def units (x y l : Int) := (if x=l then 2 else 0) + (if y=l then 1 else 0)

theorem tally (q : Roster P r t) (he : (q.extra s).length=0) (hm : q.matched s=2)
    (a : Bool) (f : Int → Int) (l : Int) :
    (port P r t (if a then alpha r else beta r) s).countP
      (fun i => f (Light.lane P r i) == l) =
    units (f (pos q (if a then !s else s))) (f (pos q (if a then s else !s))) l := by
  have hp := trio q a he hm
  have hw := (lane_prior_eq q.wu_pre).symm
  have hv := (lane_prior_eq q.wd_pre).symm
  have hh : port P r t (if a then alpha r else beta r) s =
      (layerPhases P r t).filter (fun i => (if a then alpha r i else beta r i)==s) :=
    by cases a <;> rfl
  rw [hh,List.Perm.countP_eq _ hp]
  cases s <;> cases a <;>
    simp [into,pos,lead,units,List.countP_cons,hw,hv] <;> split <;> split <;> omega

theorem arrive (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (q : Roster P r t) (he : (q.extra s).length=0) (hm : q.matched s=2) (l : Int) :
    slot P r (edge t s) (!s) true l = units (pos q s) (pos q (!s)) l := by
  rw [incoming h hz q.odd]
  exact tally q he hm false id l

theorem depart (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (q : Roster P r t) (he : (q.extra s).length=0) (hm : q.matched s=2) (l : Int) :
    slot P r (edge t s) (!s) false l =
      units (jump P r s (pos q (!s))) (jump P r s (pos q s)) l := by
  rw [outgoing h hz q.odd]
  exact tally q he hm true (jump P r s) l

theorem unaligned (q : Roster P r t) (ha : q.align=false) (s : Bool) :
    pos q s ≠ jump P r s (pos q (!s)) := by
  have hu : Light.lane P r q.up ≠ jump P r true (Light.lane P r q.down) := by
    exact of_decide_eq_false ha
  cases s
  · intro hx
    exact hu ((jump_flip (s:=true)).mp hx).symm
  · exact hu

end LangtonsAnt.OddTransit.Pelagic
