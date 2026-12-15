import AtollCycle
import PelagicTally

/-! # Reading the incident counts on one lane from a roster -/
namespace LangtonsAnt.OddTransit.Atoll
open TwoCellDiagonal Light Current Pelagic Wall
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

def spares (q : Roster P r t) (s : Bool) : List Int :=
  (q.extra s).map (Light.lane P r)

def whites (q : Roster P r t) (s : Bool) (l : Int) :=
  (if beta r q.wu==s then mark (pos q true) l else 0) +
  (if beta r q.wd==s then mark (pos q false) l else 0) +
  amount (spares q s) l

private theorem colored (q : Roster P r t) {i : Nat} (hi : i∈layerPhases P r t)
    (h : r i=false) : alpha r i=beta r i := by
  have hh := (inDir_horizontal_iff r i).mpr ((mem_layerPhases.mp hi).2.symm ▸ q.odd)
  cases e : inDir r i <;>
    simp [alpha,beta,e,outDir,h,turn,Direction.right,Direction.horizontal] at hh ⊢

theorem roster_port (q : Roster P r t) (s a : Bool) :
    (port P r t (if a then alpha r else beta r) s).Perm
      (([q.up,q.down,q.wu,q.wd].filter fun i =>
        (if a then alpha r i else beta r i)==s) ++ q.extra s) := by
  let p := fun i => (if a then alpha r i else beta r i)==s
  let xs := [q.up,q.down,q.wu,q.wd]
  have hn : xs.Nodup := by
    have h₁ := q.up_black
    have h₂ := q.down_black
    have h₃ := q.wu_white
    have h₄ := q.wd_white
    have h₅ := q.up_beta
    have h₆ := q.down_beta
    have := q.sep
    simp [xs]
    grind
  have hr : (xs.filter p ++ q.extra s).Nodup := by
    refine List.nodup_append.mpr ⟨hn.filter _,(layerPhases_nodup _ _ _).filter _,?_⟩
    intro i hi j hj he
    subst j
    have h₀ := (List.mem_filter.mp hi).1
    have := q.eligible hj
    simp [xs] at h₀
    grind
  have hp : port P r t (if a then alpha r else beta r) s=(layerPhases P r t).filter p := by
    cases a <;> rfl
  rw [hp]
  apply (List.perm_ext_iff_of_nodup ((layerPhases_nodup _ _ _).filter _) hr).mpr
  intro i
  rw [List.mem_append,List.mem_filter,List.mem_filter]
  constructor
  · rintro ⟨hi,hw⟩
    have hc : alpha r i=s ∨ beta r i=s := by
      simp only [p,beq_iff_eq] at hw
      split at hw <;> grind
    have := q.touch hi hc
    simp only [xs,List.mem_cons]
    grind
  · rintro (⟨hi,hw⟩|he)
    · refine ⟨?_,hw⟩
      simp [xs] at hi
      rcases hi with rfl|rfl|rfl|rfl
      · exact q.up_mem
      · exact q.down_mem
      · exact q.wu_mem
      · exact q.wd_mem
    · have hi := (q.eligible he).1
      have hb := q.directs he
      exact ⟨hi,by simp [p,colored q hi (q.white he),hb]⟩

private theorem picked (P : Nat) (r : Nat → Bool) (l : Int) (p : Nat → Bool)
    (i : Nat) (xs : List Nat) :
    ((i::xs).filter p).countP (fun a => Light.lane P r a==l) =
      (if p i then mark (Light.lane P r i) l else 0) +
      (xs.filter p).countP (fun a => Light.lane P r a==l) := by
  cases hp : p i <;> simp [hp,mark,List.countP_cons]
  split <;> omega

theorem slot_cost (q : Roster P r t) (s a : Bool) (l : Int) :
    slot P r t s a l=whites q s l+mark (pos q (if a then !s else s)) l := by
  rw [slot,List.Perm.countP_eq _ (roster_port q s a),List.countP_append]
  simp only [picked,List.filter_nil,List.countP_nil]
  have hu := colored q q.wu_mem q.wu_white
  have hd := colored q q.wd_mem q.wd_white
  cases s <;> cases a <;> simp [whites,pos,lead,spares,amount,List.countP_map,hu,hd,
    q.up_alpha,q.up_beta,q.down_alpha,q.down_beta,←lane_prior_eq q.wu_pre,←lane_prior_eq q.wd_pre,
    Function.comp_def] <;> omega

end LangtonsAnt.OddTransit.Atoll
