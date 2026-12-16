import SnowTwinFamily

/-!
# Cutting a coil at its unique lower fringe

For a nonempty completed coil, the last queried site is one
diagonal unit above and behind the endpoint. There is no room
for a black turn there: its predecessor would violate the old
u-wall. The white read can therefore be removed without losing
any initially marked cell. The remaining past lies on a strict
side of the newly exposed endpoint.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Fringe

structure Open (s : Trace) (d : Bool) : Prop where
  edge : ∀ z, s.hit z → v d s.head.pos<v d z
  face : s.head.dir=east (!d)

variable {s : Trace} {d : Bool} {x y : Int} {k i : Nat}

theorem coords {p q : Point} (hu : u d p=u d q) (hv : v d p=v d q) : p=q := by
  apply Prod.ext <;> cases d <;> simp [u,v] at hu hv <;> omega

theorem lip (h : Ready s d x y k) (hn : s.n=i+2) :
    u d (site s (i+1))=x-1 ∧ v d (site s (i+1))=y+1 ∧
    dir s (i+1)=east (!d) ∧ bit s (i+1)=false := by
  have hd : dir s (i+2)=north d := by rw [←hn];exact h.pose.dir
  have hx : u d (site s (i+2))=x := by rw [←hn];exact h.pose.a
  have hy : v d (site s (i+2))=y := by rw [←hn];exact h.pose.b
  rw [nextSite s (i+1),hd] at hx hy
  have hu : u d (move (site s (i+1)) (north d))=u d (site s (i+1))+1 :=
    (vert d true _).1
  have hv : v d (move (site s (i+1)) (north d))=v d (site s (i+1))-1 :=
    (vert d true _).2
  have ha : u d (site s (i+1))=x-1 := by omega
  refine ⟨ha,by omega,?_⟩
  rw [nextDir s (i+1)] at hd
  have he : dir s (i+1)=turn (!(bit s (i+1))) (north d) := by
    rw [←hd,backward]
  cases hc : bit s (i+1) with
  | false =>
    rw [hc] at he
    refine ⟨?_,rfl⟩
    rw [he]
    cases d <;> rfl
  | true =>
    rw [hc] at he
    have hr : dir s (i+1)=east d := by rw [he];cases d <;> rfl
    have hb := (h.box (site s i) ⟨i,by omega,rfl⟩).1
    rw [nextSite s i,hr] at ha
    have hh : u d (move (site s i) (east d))=u d (site s i)+1 := (horiz d true _).1
    omega

theorem trim (h : Ready s d x y k) (hn : s.n=i+2) :
    ∃ t : Trace, Open t d ∧ t.n+1=s.n ∧ t.cost=s.cost ∧ Preserves t s t.n := by
  obtain ⟨hu,hv,hd,hc⟩ := lip h hn
  have hf := s.fresh (i+1) (by omega)
  have hw : site s (i+1)∉s.seed.black := by
    intro he
    have hg : bit s (i+1)=true := by
      unfold bit;rw [hf.ink];exact decide_eq_true he
    rw [hg] at hc
    contradiction
  have used (p : Point) (hp : p∈s.seed.black) : Seen s.seed.toState (i+1) p := by
    obtain ⟨j,hj,hp'⟩ := s.used p hp
    by_cases hl : j<i+1
    · exact ⟨j,hl,hp'⟩
    rw [show j=i+1 by omega] at hp'
    rw [←hp'] at hp
    exact (hw hp).elim
  let t : Trace := ⟨s.seed,i+1,s.clean,used,fun j hj => s.fresh _ (by omega)⟩
  refine ⟨t,⟨?_,hd⟩,hn.symm,rfl,fun _ _ => ⟨rfl,rfl⟩⟩
  rintro z ⟨j,hj,he⟩
  change j<i+1 at hj
  change site s j=z at he
  have hb := h.box z ⟨j,by omega,he⟩
  change v d (site s (i+1))<v d z
  have ha := hb.2.2.1
  by_cases hz : v d z=y+1
  · have hg := coords ((hb.2.2.2.2 hz).trans hu.symm) (hz.trans hv.symm)
    exact (hf j hj (he.trans hg)).elim
  omega

#print axioms lip
#print axioms trim
end LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Fringe
