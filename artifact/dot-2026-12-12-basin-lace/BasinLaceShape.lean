import BasinLaceFour
import BasinIsles
import BasinTierCounts

/-!
# Small cut footprints at short range

For a five-point footprint, the four-height shelf and the adjacent
partner of its fifth point give a single interval. At six points we
use the same argument as on the longer horizon, replacing the old
nine-column escape by the actual number of distinct points.
-/
namespace LangtonsAnt.Basin.Lace

variable {s : State} {N k : Nat} {X Y : Int}

theorem extra (hm : Many s N X k) (ys : List Int) (hl : ys.length<k) :
    ∃ y, Hit s N X y ∧ y∉ys := by
  apply Classical.byContradiction
  intro h
  obtain ⟨zs,hn,hz,ha⟩ := hm
  have hsub : zs⊆ys := by
    intro z hm
    exact Classical.byContradiction fun he => h ⟨z,ha z hm,he⟩
  have := hn.length_le_of_subset hsub
  omega

theorem outside (hm : Many s N X 6) (Y : Int) :
    ∃ z, Hit s N X z ∧ (z<Y ∨ Y+4<z) := by
  obtain ⟨z,hz,he⟩ := extra hm [Y,Y+1,Y+2,Y+3,Y+4] (by simp)
  simp at he
  exact ⟨z,hz,by omega⟩

theorem five_band (hs : s.pos.1<X) (hc : Clear s X)
    (he : X+3≤(run s N).pos.1) (hn : ¬Many s N X 6) :
    ∃ L, Band s N X L 4 := by
  obtain ⟨z,h0,h1,h2,h3⟩ := four hs hc he
  have h5 : Many s N X 5 := Tier.five hs (fun p hp _ => hc p hp) he
  obtain ⟨u,hu,ho⟩ := extra h5 [z-1,z,z+1,z+2] (by simp)
  simp at ho
  have hf (v : Int) (hv : Hit s N X v) : v=u ∨ v=z-1 ∨ v=z ∨ v=z+1 ∨ v=z+2 := by
    apply Classical.byContradiction
    intro hh
    apply hn
    refine ⟨[v,u,z-1,z,z+1,z+2],by simp;omega,rfl,?_⟩
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have hu' : u=z-2 ∨ u=z+3 := by
    rcases Tier.neighbor hs (by omega) hu with h|h <;> have := hf _ h <;> omega
  refine ⟨min (z-1) u,?_⟩
  intro y hy
  have := hf y hy
  omega

theorem five_block (hs : s.pos.1<X) (he : X+3≤(run s N).pos.1)
    (hl : Many s N X 6) (hm : ¬Many s N X 7) (h0 : Hit s N X Y) (h1 : Hit s N X (Y+1))
    (h2 : Hit s N X (Y+2)) (h3 : Hit s N X (Y+3)) (h4 : Hit s N X (Y+4)) :
    ∃ L, Band s N X L 5 := by
  obtain ⟨u,hu,hout⟩ := outside hl Y
  have hf := exhaust hm [u,Y,Y+1,Y+2,Y+3,Y+4] (by simp;omega) rfl (by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have hl : Y-1≤u ∧ u≤Y+5 := by
    rcases Tier.neighbor hs (by omega) hu with h|h <;> have := hf _ h <;> simp at this <;> omega
  refine ⟨min u Y,?_⟩
  intro z hz
  have := hf z hz
  simp at this; omega

theorem islands_or_band (hs : s.pos.1<X) (hc : Clear s X) (he : X+3≤(run s N).pos.1)
    (hl : Many s N X 6) (hm : ¬Many s N X 7) :
    (∃ L, Band s N X L 5) ∨ ∃ L r, Apart r ∧ Islands s N X L r := by
  obtain ⟨Y,h0,h1,h2,h3⟩ : ∃ y, Hit s N X y ∧ Hit s N X (y+1) ∧
      Hit s N X (y+2) ∧ Hit s N X (y+3) := by
    obtain ⟨z,h0,h1,h2,h3⟩ := four hs hc he
    refine ⟨z-1,h0,?_,?_,?_⟩
    · rwa [show z-1+1=z by omega]
    · rwa [show z-1+2=z+1 by omega]
    · rwa [show z-1+3=z+2 by omega]
  by_cases hleft : Hit s N X (Y-1)
  · left
    apply five_block hs he hl hm hleft
    · rwa [show Y-1+1=Y by omega]
    · rwa [show Y-1+2=Y+1 by omega]
    · rwa [show Y-1+3=Y+2 by omega]
    · rwa [show Y-1+4=Y+3 by omega]
  by_cases hr : Hit s N X (Y+4)
  · exact .inl (five_block hs he hl hm h0 h1 h2 h3 hr)
  obtain ⟨u,hu,ho⟩ := outside hl Y
  have hfar (t : Int) (ht : Hit s N X t) : t≠Y-1 ∧ t≠Y+4 :=
    ⟨fun e => hleft (e ▸ ht),fun e => hr (e ▸ ht)⟩
  obtain ⟨v,hv,hv',hp⟩ : ∃ v, Hit s N X v ∧ Hit s N X (v+1) ∧ (v≤Y-3 ∨ Y+5≤v) := by
    have := hfar u hu
    rcases Tier.neighbor hs (by omega) hu with h|h
    · have h' := hfar _ h
      exact ⟨u-1,h,by rwa [show u-1+1=u by omega],by omega⟩
    · have h' := hfar _ h
      exact ⟨u,hu,h,by omega⟩
  have hf := exhaust hm [v,v+1,Y,Y+1,Y+2,Y+3] (by simp;omega) rfl (by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  right
  refine ⟨Y,v-Y,by unfold Apart;omega,?_⟩
  intro z hz
  have := hf z hz
  simp at this;omega

end LangtonsAnt.Basin.Lace
