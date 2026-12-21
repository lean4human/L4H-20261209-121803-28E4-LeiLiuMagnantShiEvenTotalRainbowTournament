-- trureturing-ref: 775935691cbcfb5437c73b046757cfe04ff96ca1
import Target
import D5.S3.Combinatorics.Graph.Walks.Tournaments.TotalRainbowConnectionSix
import Batteries.Tactic.OpenPrivate

open D5.S3.Combinatorics.Graph.Walks.Tournaments.TotalRainbowConnectionSix

open private TotalColouring TotalColouring.mk TotalColouring.vertex TotalColouring.arc pathColours
  TotalRainbowConnected
  from D5.S3.Combinatorics.Graph.Walks.Tournaments.TotalRainbowConnectionSix

/-- The path color lists agree up to moving the internal vertex colors after the arc colors. -/
private theorem leiLiuPathColoursPerm {V : Type} {R : V → V → Prop} {m : ℕ}
    (c : TotalColouring R m) (edgeColor : V → V → Fin m)
    (hedge : ∀ u v (h : R u v), edgeColor u v = TotalColouring.arc c u v h)
    (u : V) (tail : List V) (h : (u :: tail).IsChain R) :
    List.Perm (pathColours c u tail h)
      (((u :: tail).zipWith edgeColor tail) ++ (tail.dropLast.map (TotalColouring.vertex c))) := by
  induction tail generalizing u with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [pathColours, hedge u a (List.isChain_pair.mp h)]
    | cons b rest =>
      have hstep := List.isChain_cons_cons.mp h
      simp only [pathColours, List.zipWith_cons_cons, List.dropLast_cons_cons,
        List.map_cons, List.cons_append]
      rw [hedge u a hstep.1]
      exact (((ih a hstep.2).cons (TotalColouring.vertex c a)).trans List.perm_middle.symm).cons _

private theorem leiLiuColorable_iff {V : Type} (R : V → V → Prop)
    (fallback : V) (m : ℕ) :
    LeiLiuMagnantShi20Ordinary.Colorable R m ↔
      ∃ c : TotalColouring R m, TotalRainbowConnected c := by
  constructor
  · rintro ⟨vertexColor, edgeColor, paths⟩
    let c : TotalColouring R m := TotalColouring.mk vertexColor (fun u v _ => edgeColor u v)
    refine ⟨c, ?_⟩
    intro u v
    obtain ⟨path, hhead, hlast, hnodup, hchain, hrainbow⟩ := paths u v
    cases path with
    | nil => simp at hhead
    | cons a tail =>
      have hau : a = u := by simpa using hhead
      subst a
      let p : DirectedPath R u v := ⟨tail, hchain, hnodup, hlast⟩
      exact ⟨p, (leiLiuPathColoursPerm c edgeColor (fun _ _ _ => rfl)
        u tail hchain).symm.nodup hrainbow⟩
  · rintro ⟨c, hc⟩
    classical
    -- A vertex color supplies a default for ordered pairs that are not arcs.
    let edgeColor (u v : V) : Fin m := if h : R u v then TotalColouring.arc c u v h else
      TotalColouring.vertex c fallback
    have hedge (u v : V) (h : R u v) : edgeColor u v = TotalColouring.arc c u v h := by
      simp [edgeColor, h]
    refine ⟨TotalColouring.vertex c, edgeColor, ?_⟩
    intro u v
    obtain ⟨p, hp⟩ := hc u v
    exact ⟨u :: p.val, rfl, p.property.2.2, p.property.2.1, p.property.1,
      (leiLiuPathColoursPerm c edgeColor hedge u p.val p.property.1).nodup hp⟩

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨R, hcard, htournament, _, hnumber, _⟩ :=
    TransitiveReplacement.familyAtOrder 8 (by decide)
  let palettes : Set ℕ := {m | ∃ c : TotalColouring R m, TotalRainbowConnected c}
  have hinf : sInf palettes = 6 := hnumber
  have hnonempty : palettes.Nonempty := Nat.nonempty_of_sInf_eq_succ (k := 5) hinf
  have hsix : 6 ∈ palettes := hinf ▸ Nat.sInf_mem hnonempty
  refine ⟨8, 6, by decide, by decide, by decide, TransitiveReplacement.FamilyVertex (8 - 8),
    inferInstance, hcard, R, ?_, (leiLiuColorable_iff R (Sum.inl 0) 6).2 hsix, ?_⟩
  · refine ⟨htournament.1, ?_⟩
    intro u v huv
    have hor := (xor_iff_or_and_not_and _ _).mp (htournament.2 u v huv)
    tauto
  · intro m hm hcolor
    have hmem : m ∈ palettes := (leiLiuColorable_iff R (Sum.inl 0) m).1 hcolor
    exact Nat.notMem_of_lt_sInf (hinf.symm ▸ hm) hmem
