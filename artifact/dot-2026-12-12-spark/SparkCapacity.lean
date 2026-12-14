import SparkBalance

/-!
# When five departures share a side

A covered face has at most four departures by definition. Conversely,
an interior face with at most one departure is covered: its only
incident visits are the two through phases. A covered neighbor of a
thin row thus forces either seven visits, or a covered far face on
the six-visit row at the other end.
-/
namespace LangtonsAnt.OddTransit.Spark
open TwoCellDiagonal Wall
open Light (atRow neighbor OpenEnd Face FourLabel)
variable {P : Nat} {r : Nat → Bool} {t : Int} {b : Bool}

theorem capacity (hf : FourLabel P r t b) : traffic P r t (beta r) b ≤ 4 := by
  obtain ⟨q⟩ := hf
  let l := (layerPhases P r t).filter (fun i => beta r i == b)
  have hd : l.Nodup := ((List.nodup_range.filter _).filter _)
  have hs : l ⊆ [q.up,q.down,q.wu,q.wd] := by
    intro i hi
    obtain ⟨hm,hb⟩ := List.mem_filter.mp hi
    simpa using q.cover i hm (.inr (beq_iff_eq.mp hb))
  exact hd.length_le_of_subset hs

theorem scarce (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hl : botLayer P r < t) (hu : t < topLayer P r) (ht : t%2=1)
    (hc : traffic P r t (beta r) b ≤ 1) : FourLabel P r t b := by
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
  have h₁ : alpha r u=false := by cases e : alpha r u <;> grind
  have h₂ : alpha r v=true := by cases e : alpha r v <;> grind
  have ha : traffic P r t (alpha r) b ≤ 1 := by rw [balance h hz];exact hc
  refine ⟨u,v,p,q,mu,mv,mp,mq,h₁,h₂,bu,bv,cu,cv,cp,cq,hp,hq,sep,?_⟩
  intro i hi e
  cases b
  · rcases e with e|e
    · exact .inl (traffic_unique ha hi mu e h₁)
    · exact .inr (.inl (traffic_unique hc hi mv e bv))
  · rcases e with e|e
    · exact .inr (.inl (traffic_unique ha hi mv e h₂))
    · exact .inl (traffic_unique hc hi mu e bu)

theorem crowded (A : OpenEnd P r t b) (hk : 2 ≤ (wordDrift P r).1) :
    5 ≤ traffic P r (neighbor t (!b)) (beta r) b := by
  obtain ⟨u,eu,hu,uv⟩ := pack A hk
  have hs : u ⊆ (layerPhases P r (neighbor t (!b))).filter (fun i => beta r i == b) := by
    intro i hi
    obtain ⟨hm,he⟩ := uv i hi
    exact List.mem_filter.mpr ⟨hm,by cases b <;> simp [beta,he,north]⟩
  exact eu ▸ hu.length_le_of_subset hs

theorem all_but_one (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hl : botLayer P r < t) (hu : t < topLayer P r) (ht : t%2=1)
    (hv : visits P r t ≤ 6) (hc : 5 ≤ traffic P r t (beta r) b) :
    FourLabel P r t (!b) := by
  have := total P r t (beta r) b
  exact scarce h hz hl hu ht (by omega)

end LangtonsAnt.OddTransit.Spark
