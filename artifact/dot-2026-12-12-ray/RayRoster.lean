import RayFlux

/-!
# Matched and unmatched white phases

A roster remembers both transits and their two stable-rank predecessors.
The remaining phases on each side are white bounces. Their order below
is arbitrary and carries no physical or rank information.
-/
namespace LangtonsAnt.OddTransit.Ray
open TwoCellDiagonal Wall
open Light (Face FourLabel)
variable {P : Nat} {r : Nat → Bool} {t : Int} {b : Bool} {i : Nat}

structure Roster (P : Nat) (r : Nat → Bool) (t : Int) extends Spark.Core P r t where
  odd : t%2=1
  dark : ∀ i ∈ layerPhases P r t, r i=true → i=up ∨ i=down

theorem roster (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hl : botLayer P r < t) (hu : t < topLayer P r) (ht : t%2=1)
    (hv : visits P r t ≤ 7) : Nonempty (Roster P r t) := by
  obtain ⟨u,mu,au,bu⟩ := through h hz hl hu true
  obtain ⟨v,mv,av,bv⟩ := through h hz hl hu false
  have cu := black_of_through mu ht au bu
  have cv := black_of_through mv ht av bv
  obtain ⟨p,mp,cp,hp⟩ := white_predecessor h hz mu cu
  obtain ⟨q,mq,cq,hq⟩ := white_predecessor h hz mv cv
  have ne : u ≠ v := by intro he; subst v;rw [bu] at bv;contradiction
  have sep : p ≠ q := by
    rintro rfl
    exact ne (predecessor_injective h (mem_layerPhases.mp mu).1 (mem_layerPhases.mp mv).1 hp hq)
  let z : Spark.Core P r t := ⟨u,v,p,q,mu,mv,mp,mq,by cases e : alpha r u <;> grind,
    by cases e : alpha r v <;> grind,bu,bv,cu,cv,cp,cq,hp,hq,sep⟩
  refine ⟨z,ht,?_⟩
  intro i hi ci
  have hh := (inDir_horizontal_iff r i).mpr ((mem_layerPhases.mp hi).2.symm ▸ ht)
  have ha : alpha r i ≠ beta r i := by
    cases ed : inDir r i <;>
      simp [alpha,beta,ed,outDir,ci,turn,Direction.left,Direction.horizontal] at hh ⊢
  cases e : beta r i with
  | true => exact .inl (unique_transit h hz ht hv hi mu (e ▸ ha) e au bu)
  | false => exact .inr (unique_transit h hz ht hv hi mv (e ▸ ha) e av bv)

namespace Roster
variable (q : Roster P r t)

def extra (b : Bool) := (layerPhases P r t).filter fun i =>
  decide (i≠q.up ∧ i≠q.down ∧ i≠q.wu ∧ i≠q.wd ∧ beta r i=b)

theorem eligible (he : i ∈ q.extra b) :
    i ∈ layerPhases P r t ∧ i≠q.up ∧ i≠q.down ∧ i≠q.wu ∧ i≠q.wd ∧ beta r i=b := by
  simpa [extra] using he

theorem white (he : i ∈ q.extra b) : r i=false := by
  obtain ⟨hi,ha,hb,_⟩ := q.eligible he
  cases e : r i
  · rfl
  · exact ((q.dark i hi e).elim ha hb).elim

theorem directs (he : i ∈ q.extra b) : beta r i=b :=
  (q.eligible he).2.2.2.2.2

theorem touch (hi : i ∈ layerPhases P r t) (hc : alpha r i=b ∨ beta r i=b) :
    i=q.up ∨ i=q.down ∨ i=q.wu ∨ i=q.wd ∨ i ∈ q.extra b := by
  by_cases h₁ : i=q.up
  · exact .inl h₁
  by_cases h₂ : i=q.down
  · exact .inr (.inl h₂)
  have ci : r i=false := by
    cases e : r i
    · rfl
    · exact ((q.dark i hi e).elim h₁ h₂).elim
  have eq : alpha r i=beta r i := by
    have hh := (inDir_horizontal_iff r i).mpr ((mem_layerPhases.mp hi).2.symm ▸ q.odd)
    cases ed : inDir r i <;>
      simp [alpha,beta,ed,outDir,ci,turn,Direction.right,Direction.horizontal] at hh ⊢
  have hb : beta r i=b := hc.elim (eq.symm.trans ·) id
  simp [extra,hi,h₁,h₂,hb]
  grind

def face (hn : q.extra b = []) : Face P r t b where
  up := q.up
  down := q.down
  wu := q.wu
  wd := q.wd
  up_mem := q.up_mem
  down_mem := q.down_mem
  wu_mem := q.wu_mem
  wd_mem := q.wd_mem
  up_alpha := q.up_alpha
  down_alpha := q.down_alpha
  up_beta := q.up_beta
  down_beta := q.down_beta
  up_black := q.up_black
  down_black := q.down_black
  wu_white := q.wu_white
  wd_white := q.wd_white
  wu_pre := q.wu_pre
  wd_pre := q.wd_pre
  sep := q.sep
  cover i hi hc := by simpa [hn] using q.touch hi hc

theorem shields (he : q.extra b = [i]) : q.toCore.shields i b := by
  intro j hj hc
  simpa [he] using q.touch hj hc

theorem total : 4 + (q.extra false).length + (q.extra true).length ≤ visits P r t := by
  let a := [q.up,q.down,q.wu,q.wd]
  have nda : a.Nodup := by
    have h₁ := q.up_black
    have h₂ := q.down_black
    have h₃ := q.wu_white
    have h₄ := q.wd_white
    have h₅ := q.up_beta
    have h₆ := q.down_beta
    have := q.sep
    simp [a]
    grind
  have nd (s : Bool) : (q.extra s).Nodup := (List.nodup_range.filter _).filter _
  have he : (q.extra false ++ q.extra true).Nodup := by
    refine List.nodup_append.mpr ⟨nd _,nd _,?_⟩
    intro i hi j hj e
    subst j
    have := q.directs hi
    rw [q.directs hj] at this
    contradiction
  have hn : (a ++ (q.extra false ++ q.extra true)).Nodup := by
    refine List.nodup_append.mpr ⟨nda,he,?_⟩
    intro i hi j hj e
    subst j
    simp [a] at hi
    rcases List.mem_append.mp hj with hj|hj <;> have := q.eligible hj <;> grind
  have sub : a ++ (q.extra false ++ q.extra true) ⊆ layerPhases P r t := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · simp [a] at hi
      rcases hi with rfl|rfl|rfl|rfl
      · exact q.up_mem
      · exact q.down_mem
      · exact q.wu_mem
      · exact q.wd_mem
    · rcases List.mem_append.mp hi with hi|hi <;> exact (q.eligible hi).1
  have := hn.length_le_of_subset sub
  simp [a] at this
  unfold visits
  omega

end Roster
end LangtonsAnt.OddTransit.Ray
