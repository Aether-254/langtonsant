import BasinStraitFrame

/-!
# Evidence independent of the numerical proof tree

The seed mask is the common 2×2 low corner. The signed extra
contacts differ by western profile. They are immutable evidence,
not a claim about current ink or about the order of first queries.
The remote contacts and the high anchor are not truncated to the
western boundary of the ordinary bit-mask sheet.
-/
namespace LangtonsAnt.Basin.Strait
open Grid Cone Inlet
open Cape.Channel (rank Proven seed shifted)

def extra (q : Bool) : Shape → List Point
  | .vacant => []
  | .single => [(-1,rank q 3),(-1,rank q 4),(0,rank q 3),(0,rank q 4)]
  | .remote => [(-3,rank q 3),(-2,rank q 3),(-3,rank q 4),(-2,rank q 4),(-1,rank q 15)]

variable {s : State} {q : Bool} {m : Shape} {X y : Int} {p : Point}

theorem Frame.seed (e : Frame s q X y m) :
    Proven s X (base 9 q y) (seed q .plain) := by
  have h₀ := (Proven.empty s X (base 9 q y)).both (k:=0) (by omega)
    (by rw [Int.add_zero];exact e.trigger.low) (by rw [Int.add_zero];exact e.trigger.flank)
  exact h₀.both (k:=1) (by omega) e.lower.1 e.lower.2

theorem Frame.single_hits (e : Frame s q X y .single) :
    At s q (X-1) (y+3) ∧ At s q (X-1) (y+4) ∧ At s q X (y+3) ∧ At s q X (y+4) := by
  obtain ⟨i,hp⟩ := e.profile
  obtain ⟨k,_,h₀,h₁,h₂,h₃,_⟩ := e.bounce i hp
  cases q
  · exact ⟨⟨_,h₁⟩,⟨_,h₂⟩,⟨_,h₀⟩,⟨_,h₃⟩⟩
  exact ⟨⟨_,h₂⟩,⟨_,h₁⟩,⟨_,h₃⟩,⟨_,h₀⟩⟩

theorem Frame.remote_hits (e : Frame s q X y .remote) :
    At s q (X-3) (y+3) ∧ At s q (X-2) (y+3) ∧
      At s q (X-3) (y+4) ∧ At s q (X-2) (y+4) ∧ At s q (X-1) (y+15) := by
  obtain ⟨x,a,b,r⟩ := e.profile
  have h := b.first.start
  rw [r.adjacent,r.exact_height] at h
  obtain ⟨k,h₀,h₁,h₂,h₃,_⟩ := r.turn
  cases q
  · exact ⟨⟨_,h₂⟩,⟨_,h₁⟩,⟨_,h₃⟩,⟨_,h₀⟩,h⟩
  exact ⟨⟨_,h₁⟩,⟨_,h₂⟩,⟨_,h₀⟩,⟨_,h₃⟩,h⟩

theorem Frame.extra (e : Frame s q X y m) (hp : p ∈ Strait.extra q m) :
    Seen s (X+p.1) (base 9 q y+p.2) := by
  cases m
  · cases hp
  · obtain ⟨hu,hv,hw,hz⟩ := e.single_hits
    simp only [Strait.extra,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;>
      simp only [shifted,Int.add_zero,←Int.sub_eq_add_neg]
    · exact hu
    · exact hv
    · exact hw
    exact hz
  obtain ⟨hu,hv,hw,hz,ha⟩ := e.remote_hits
  simp only [Strait.extra,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> simp only [shifted,←Int.sub_eq_add_neg]
  · exact hu
  · exact hv
  · exact hw
  · exact hz
  exact ha

end LangtonsAnt.Basin.Strait
