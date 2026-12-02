import FormalConjectures.ErdosProblems.«150»

/-! The five-cycle witness follows @malikfassi and @jacklarmer. We count all its minimal cuts by finite enumeration. -/

open SimpleGraph Erdos150 Set

theorem OMA.solution : type_of% @Erdos150.erdos_150.variants.erdos_nesetril := by
  intro h
  let G := cycleGraph 5
  let C := Finset.univ.filter fun T : Finset (Fin 5) =>
    ¬ (G.induce (T : Set _)ᶜ).Preconnected ∧
    ∀ S : Finset (Fin 5), S ⊂ T → (G.induce (S : Set _)ᶜ).Preconnected
  have hc : C.card = 5 := by decide +kernel
  have b := ncard_le_ncard_of_injOn (s := (C : Set (Finset (Fin 5)))) (t := {T | IsMinimalCut G T})
    (fun T => (T : Set _)) (fun T hT => by
      obtain ⟨hd, hm⟩ := (Finset.mem_filter.mp hT).2
      refine ⟨hd, fun S hS => ?_⟩
      lift S to Finset (Fin 5) using S.toFinite
      exact hm S (Finset.coe_ssubset.mp hS)) Finset.coe_injective.injOn
  have u := le_csSup (s := {k | ∃ F : SimpleGraph (Fin 5), {T | IsMinimalCut F T}.ncard = k})
    ⟨(univ : Set (Set (Fin 5))).ncard, fun _ ⟨_, e⟩ => e ▸ ncard_le_ncard (subset_univ _)⟩ ⟨G, rfl⟩
  change _ ≤ maxMinimalCuts 5 at u
  simp [hc] at b
  have : maxMinimalCuts 5 = 3 := h 1
  omega
