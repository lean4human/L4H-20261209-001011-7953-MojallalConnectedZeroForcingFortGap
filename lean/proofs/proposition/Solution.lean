import Target
import Mathlib

open scoped BigOperators

private def seedNeighbors (v : Fin 11) : List (Fin 11) :=
  ![[1, 2, 3, 9], [0, 2, 6, 10], [0, 1, 5, 8], [0, 4], [3, 5],
    [2, 4], [1, 7], [6, 8], [2, 7], [0], [1]] v

private def seedGraph : SimpleGraph (Fin 11) where
  Adj v u := u ∈ seedNeighbors v
  symm := by
    constructor
    change ∀ v u : Fin 11, u ∈ seedNeighbors v → v ∈ seedNeighbors u
    decide
  loopless := by
    constructor
    change ∀ v : Fin 11, v ∉ seedNeighbors v
    decide

private def seedCert (i : Fin 4) : Finset (Fin 11) :=
  ![{0, 4, 5, 9, 10}, {1, 7, 8, 9, 10}, {2, 3, 4, 6, 7}, {2, 3, 5, 6, 8}] i

private theorem seed_rule (F : Finset (Fin 11)) (hF : mojallal62Fort seedGraph F)
    (v u : Fin 11) (hu : u ∈ seedNeighbors v) :
    v ∈ F ∨ u ∉ F ∨ ∃ w ∈ (seedNeighbors v).erase u, w ∈ F := by
  have nodup : ∀ v : Fin 11, (seedNeighbors v).Nodup := by decide
  refine or_iff_not_imp_left.mpr fun hv => or_iff_not_imp_left.mpr fun huF => ?_
  obtain ⟨w, hwF, hw, hwu⟩ := hF.2 v hv u (by simpa using huF) hu
  exact ⟨w, (nodup v).mem_erase_iff.mpr ⟨hwu, hw⟩, hwF⟩

private theorem seed_hits (F : Finset (Fin 11)) (hF : mojallal62Fort seedGraph F) :
    (9 : Fin 11) ∈ F ∨ (3 : Fin 11) ∈ F := by
  have Fne : 0 ∈ F ∨ 1 ∈ F ∨ 2 ∈ F ∨ 3 ∈ F ∨ 4 ∈ F ∨ 5 ∈ F ∨ 6 ∈ F ∨ 7 ∈ F ∨ 8 ∈ F ∨ 9 ∈ F ∨ 10 ∈ F := by
    simpa [Finset.Nonempty, Fin.exists_fin_succ] using hF.1
  have F0_1 : 0 ∈ F ∨ 1 ∉ F ∨ 2 ∈ F ∨ 3 ∈ F ∨ 9 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 0 1 (by decide)
  have F0_2 : 0 ∈ F ∨ 2 ∉ F ∨ 1 ∈ F ∨ 3 ∈ F ∨ 9 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 0 2 (by decide)
  have F0_3 : 0 ∈ F ∨ 3 ∉ F ∨ 1 ∈ F ∨ 2 ∈ F ∨ 9 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 0 3 (by decide)
  have F0_9 : 0 ∈ F ∨ 9 ∉ F ∨ 1 ∈ F ∨ 2 ∈ F ∨ 3 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 0 9 (by decide)
  have F1_0 : 1 ∈ F ∨ 0 ∉ F ∨ 2 ∈ F ∨ 6 ∈ F ∨ 10 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 1 0 (by decide)
  have F1_2 : 1 ∈ F ∨ 2 ∉ F ∨ 0 ∈ F ∨ 6 ∈ F ∨ 10 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 1 2 (by decide)
  have F1_6 : 1 ∈ F ∨ 6 ∉ F ∨ 0 ∈ F ∨ 2 ∈ F ∨ 10 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 1 6 (by decide)
  have F1_10 : 1 ∈ F ∨ 10 ∉ F ∨ 0 ∈ F ∨ 2 ∈ F ∨ 6 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 1 10 (by decide)
  have F2_0 : 2 ∈ F ∨ 0 ∉ F ∨ 1 ∈ F ∨ 5 ∈ F ∨ 8 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 2 0 (by decide)
  have F2_1 : 2 ∈ F ∨ 1 ∉ F ∨ 0 ∈ F ∨ 5 ∈ F ∨ 8 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 2 1 (by decide)
  have F2_5 : 2 ∈ F ∨ 5 ∉ F ∨ 0 ∈ F ∨ 1 ∈ F ∨ 8 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 2 5 (by decide)
  have F2_8 : 2 ∈ F ∨ 8 ∉ F ∨ 0 ∈ F ∨ 1 ∈ F ∨ 5 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 2 8 (by decide)
  have F3_0 : 3 ∈ F ∨ 0 ∉ F ∨ 4 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 3 0 (by decide)
  have F3_4 : 3 ∈ F ∨ 4 ∉ F ∨ 0 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 3 4 (by decide)
  have F4_3 : 4 ∈ F ∨ 3 ∉ F ∨ 5 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 4 3 (by decide)
  have F4_5 : 4 ∈ F ∨ 5 ∉ F ∨ 3 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 4 5 (by decide)
  have F5_2 : 5 ∈ F ∨ 2 ∉ F ∨ 4 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 5 2 (by decide)
  have F5_4 : 5 ∈ F ∨ 4 ∉ F ∨ 2 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 5 4 (by decide)
  have F6_1 : 6 ∈ F ∨ 1 ∉ F ∨ 7 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 6 1 (by decide)
  have F6_7 : 6 ∈ F ∨ 7 ∉ F ∨ 1 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 6 7 (by decide)
  have F7_6 : 7 ∈ F ∨ 6 ∉ F ∨ 8 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 7 6 (by decide)
  have F7_8 : 7 ∈ F ∨ 8 ∉ F ∨ 6 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 7 8 (by decide)
  have F8_2 : 8 ∈ F ∨ 2 ∉ F ∨ 7 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 8 2 (by decide)
  have F8_7 : 8 ∈ F ∨ 7 ∉ F ∨ 2 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 8 7 (by decide)
  have F9_0 : 9 ∈ F ∨ 0 ∉ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 9 0 (by decide)
  have F10_1 : 10 ∈ F ∨ 1 ∉ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 10 1 (by decide)
  grind

private theorem seed_intersect (F H : Finset (Fin 11))
    (hF : mojallal62Fort seedGraph F) (hH : mojallal62Fort seedGraph H) :
    ¬ Disjoint F H := by
  intro hd
  have Fne : 0 ∈ F ∨ 1 ∈ F ∨ 2 ∈ F ∨ 3 ∈ F ∨ 4 ∈ F ∨ 5 ∈ F ∨ 6 ∈ F ∨ 7 ∈ F ∨ 8 ∈ F ∨ 9 ∈ F ∨ 10 ∈ F := by
    simpa [Finset.Nonempty, Fin.exists_fin_succ] using hF.1
  have Hne : 0 ∈ H ∨ 1 ∈ H ∨ 2 ∈ H ∨ 3 ∈ H ∨ 4 ∈ H ∨ 5 ∈ H ∨ 6 ∈ H ∨ 7 ∈ H ∨ 8 ∈ H ∨ 9 ∈ H ∨ 10 ∈ H := by
    simpa [Finset.Nonempty, Fin.exists_fin_succ] using hH.1
  have F0_1 : 0 ∈ F ∨ 1 ∉ F ∨ 2 ∈ F ∨ 3 ∈ F ∨ 9 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 0 1 (by decide)
  have F0_2 : 0 ∈ F ∨ 2 ∉ F ∨ 1 ∈ F ∨ 3 ∈ F ∨ 9 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 0 2 (by decide)
  have F0_3 : 0 ∈ F ∨ 3 ∉ F ∨ 1 ∈ F ∨ 2 ∈ F ∨ 9 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 0 3 (by decide)
  have F0_9 : 0 ∈ F ∨ 9 ∉ F ∨ 1 ∈ F ∨ 2 ∈ F ∨ 3 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 0 9 (by decide)
  have F1_0 : 1 ∈ F ∨ 0 ∉ F ∨ 2 ∈ F ∨ 6 ∈ F ∨ 10 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 1 0 (by decide)
  have F1_2 : 1 ∈ F ∨ 2 ∉ F ∨ 0 ∈ F ∨ 6 ∈ F ∨ 10 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 1 2 (by decide)
  have F1_6 : 1 ∈ F ∨ 6 ∉ F ∨ 0 ∈ F ∨ 2 ∈ F ∨ 10 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 1 6 (by decide)
  have F1_10 : 1 ∈ F ∨ 10 ∉ F ∨ 0 ∈ F ∨ 2 ∈ F ∨ 6 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 1 10 (by decide)
  have F2_0 : 2 ∈ F ∨ 0 ∉ F ∨ 1 ∈ F ∨ 5 ∈ F ∨ 8 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 2 0 (by decide)
  have F2_1 : 2 ∈ F ∨ 1 ∉ F ∨ 0 ∈ F ∨ 5 ∈ F ∨ 8 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 2 1 (by decide)
  have F2_5 : 2 ∈ F ∨ 5 ∉ F ∨ 0 ∈ F ∨ 1 ∈ F ∨ 8 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 2 5 (by decide)
  have F2_8 : 2 ∈ F ∨ 8 ∉ F ∨ 0 ∈ F ∨ 1 ∈ F ∨ 5 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 2 8 (by decide)
  have F3_0 : 3 ∈ F ∨ 0 ∉ F ∨ 4 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 3 0 (by decide)
  have F3_4 : 3 ∈ F ∨ 4 ∉ F ∨ 0 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 3 4 (by decide)
  have F4_3 : 4 ∈ F ∨ 3 ∉ F ∨ 5 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 4 3 (by decide)
  have F4_5 : 4 ∈ F ∨ 5 ∉ F ∨ 3 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 4 5 (by decide)
  have F5_2 : 5 ∈ F ∨ 2 ∉ F ∨ 4 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 5 2 (by decide)
  have F5_4 : 5 ∈ F ∨ 4 ∉ F ∨ 2 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 5 4 (by decide)
  have F6_1 : 6 ∈ F ∨ 1 ∉ F ∨ 7 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 6 1 (by decide)
  have F6_7 : 6 ∈ F ∨ 7 ∉ F ∨ 1 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 6 7 (by decide)
  have F7_6 : 7 ∈ F ∨ 6 ∉ F ∨ 8 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 7 6 (by decide)
  have F7_8 : 7 ∈ F ∨ 8 ∉ F ∨ 6 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 7 8 (by decide)
  have F8_2 : 8 ∈ F ∨ 2 ∉ F ∨ 7 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 8 2 (by decide)
  have F8_7 : 8 ∈ F ∨ 7 ∉ F ∨ 2 ∈ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 8 7 (by decide)
  have F9_0 : 9 ∈ F ∨ 0 ∉ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 9 0 (by decide)
  have F10_1 : 10 ∈ F ∨ 1 ∉ F := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule F hF 10 1 (by decide)
  have H0_1 : 0 ∈ H ∨ 1 ∉ H ∨ 2 ∈ H ∨ 3 ∈ H ∨ 9 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 0 1 (by decide)
  have H0_2 : 0 ∈ H ∨ 2 ∉ H ∨ 1 ∈ H ∨ 3 ∈ H ∨ 9 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 0 2 (by decide)
  have H0_3 : 0 ∈ H ∨ 3 ∉ H ∨ 1 ∈ H ∨ 2 ∈ H ∨ 9 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 0 3 (by decide)
  have H0_9 : 0 ∈ H ∨ 9 ∉ H ∨ 1 ∈ H ∨ 2 ∈ H ∨ 3 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 0 9 (by decide)
  have H1_0 : 1 ∈ H ∨ 0 ∉ H ∨ 2 ∈ H ∨ 6 ∈ H ∨ 10 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 1 0 (by decide)
  have H1_2 : 1 ∈ H ∨ 2 ∉ H ∨ 0 ∈ H ∨ 6 ∈ H ∨ 10 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 1 2 (by decide)
  have H1_6 : 1 ∈ H ∨ 6 ∉ H ∨ 0 ∈ H ∨ 2 ∈ H ∨ 10 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 1 6 (by decide)
  have H1_10 : 1 ∈ H ∨ 10 ∉ H ∨ 0 ∈ H ∨ 2 ∈ H ∨ 6 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 1 10 (by decide)
  have H2_0 : 2 ∈ H ∨ 0 ∉ H ∨ 1 ∈ H ∨ 5 ∈ H ∨ 8 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 2 0 (by decide)
  have H2_1 : 2 ∈ H ∨ 1 ∉ H ∨ 0 ∈ H ∨ 5 ∈ H ∨ 8 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 2 1 (by decide)
  have H2_5 : 2 ∈ H ∨ 5 ∉ H ∨ 0 ∈ H ∨ 1 ∈ H ∨ 8 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 2 5 (by decide)
  have H2_8 : 2 ∈ H ∨ 8 ∉ H ∨ 0 ∈ H ∨ 1 ∈ H ∨ 5 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 2 8 (by decide)
  have H3_0 : 3 ∈ H ∨ 0 ∉ H ∨ 4 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 3 0 (by decide)
  have H3_4 : 3 ∈ H ∨ 4 ∉ H ∨ 0 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 3 4 (by decide)
  have H4_3 : 4 ∈ H ∨ 3 ∉ H ∨ 5 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 4 3 (by decide)
  have H4_5 : 4 ∈ H ∨ 5 ∉ H ∨ 3 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 4 5 (by decide)
  have H5_2 : 5 ∈ H ∨ 2 ∉ H ∨ 4 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 5 2 (by decide)
  have H5_4 : 5 ∈ H ∨ 4 ∉ H ∨ 2 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 5 4 (by decide)
  have H6_1 : 6 ∈ H ∨ 1 ∉ H ∨ 7 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 6 1 (by decide)
  have H6_7 : 6 ∈ H ∨ 7 ∉ H ∨ 1 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 6 7 (by decide)
  have H7_6 : 7 ∈ H ∨ 6 ∉ H ∨ 8 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 7 6 (by decide)
  have H7_8 : 7 ∈ H ∨ 8 ∉ H ∨ 6 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 7 8 (by decide)
  have H8_2 : 8 ∈ H ∨ 2 ∉ H ∨ 7 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 8 2 (by decide)
  have H8_7 : 8 ∈ H ∨ 7 ∉ H ∨ 2 ∈ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 8 7 (by decide)
  have H9_0 : 9 ∈ H ∨ 0 ∉ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 9 0 (by decide)
  have H10_1 : 10 ∈ H ∨ 1 ∉ H := by
    simpa [seedNeighbors, or_assoc, exists_or] using
      seed_rule H hH 10 1 (by decide)
  have d0 : (0 : Fin 11) ∉ F ∨ (0 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d1 : (1 : Fin 11) ∉ F ∨ (1 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d2 : (2 : Fin 11) ∉ F ∨ (2 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d3 : (3 : Fin 11) ∉ F ∨ (3 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d4 : (4 : Fin 11) ∉ F ∨ (4 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d5 : (5 : Fin 11) ∉ F ∨ (5 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d6 : (6 : Fin 11) ∉ F ∨ (6 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d7 : (7 : Fin 11) ∉ F ∨ (7 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d8 : (8 : Fin 11) ∉ F ∨ (8 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d9 : (9 : Fin 11) ∉ F ∨ (9 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  have d10 : (10 : Fin 11) ∉ F ∨ (10 : Fin 11) ∉ H := by
    exact or_iff_not_imp_left.mpr fun hv => Finset.disjoint_left.mp hd (by simpa using hv)
  grind (splits := 20)

private theorem seed_cert_fort (k : Fin 4) : mojallal62Fort seedGraph (seedCert k) := by
  fin_cases k <;> unfold mojallal62Fort seedGraph <;> decide

private theorem seed_cert_card (k : Fin 4) : 2 ≤ (seedCert k).card := by
  fin_cases k <;> decide

private theorem seed_cert_load (v : Fin 11) :
    ((Finset.univ : Finset (Fin 4)).filter (fun i => v ∈ seedCert i)).card ≤ 2 := by
  fin_cases v <;> decide

private abbrev ConeVertex (n : ℕ) := Option (Bool ⊕ (Fin n × Fin 11))

private def leaf {n : ℕ} (b : Bool) : ConeVertex n := some (Sum.inl b)

private def copyVertex {n : ℕ} (i : Fin n) (v : Fin 11) : ConeVertex n :=
  some (Sum.inr (i, v))

private def coneAdj {n : ℕ} : ConeVertex n → ConeVertex n → Prop
  | none, some _ | some _, none => True
  | some (Sum.inr (i, v)), some (Sum.inr (j, u)) => i = j ∧ seedGraph.Adj v u
  | _, _ => False

private def coneGraph (n : ℕ) : SimpleGraph (ConeVertex n) where
  Adj := coneAdj
  symm := by
    constructor
    rintro (_ | (_ | ⟨i, v⟩)) (_ | (_ | ⟨j, u⟩)) h <;> try exact h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    rintro (_ | (_ | ⟨i, v⟩)) h <;> try exact h
    exact seedGraph.loopless.irrefl v h.2

private theorem cone_connected (n : ℕ) : (coneGraph n).Connected := by
  have h (v : ConeVertex n) : (coneGraph n).Reachable none v := by
    cases v with
    | none => exact SimpleGraph.Reachable.rfl
    | some v => exact (show (coneGraph n).Adj none (some v) from trivial).reachable
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨none, h⟩

private theorem adjacent_copy {n : ℕ} {v : ConeVertex n} (hv : v ≠ none)
    (i : Fin n) (u : Fin 11) :
    (coneGraph n).Adj v (copyVertex i u) ↔
      ∃ w, v = copyVertex i w ∧ seedGraph.Adj w u := by
  constructor
  · intro h
    rcases v with _ | (_ | ⟨j, w⟩)
    · exact (hv rfl).elim
    · exact False.elim h
    · obtain ⟨rfl, hw⟩ := h
      exact ⟨w, rfl, hw⟩
  · rintro ⟨w, rfl, h⟩
    exact ⟨rfl, h⟩

private theorem adjacent_leaf {n : ℕ} (v : ConeVertex n) (b : Bool) :
    (coneGraph n).Adj v (leaf b) ↔ v = none := by
  rcases v with _ | (_ | ⟨_, _⟩) <;> simp [coneGraph, coneAdj, leaf]

private def copyEmbedding {n : ℕ} (i : Fin n) : Fin 11 ↪ ConeVertex n :=
  ⟨copyVertex i, by intro v u huv; simpa [copyVertex] using huv⟩

private theorem copyEmbedding_apply {n : ℕ} (i : Fin n) (v : Fin 11) :
    copyEmbedding i v = copyVertex i v := rfl

private def copyFort {n : ℕ} (i : Fin n) (k : Fin 4) : Finset (ConeVertex n) :=
  (seedCert k).map (copyEmbedding i)

private theorem copy_fort {n : ℕ} (i : Fin n) (k : Fin 4) :
    mojallal62Fort (coneGraph n) (copyFort i k) := by
  refine ⟨(seed_cert_fort k).1.map, ?_⟩
  intro v hv u hu huv
  obtain ⟨u, huSeed, rfl⟩ := Finset.mem_map.mp hu
  by_cases hc : v = none
  · obtain ⟨w, hw, hwu⟩ : ∃ w ∈ seedCert k, w ≠ u := by
      by_contra! h
      have hsub : seedCert k ⊆ {u} := fun w hw => by simpa using h w hw
      have := (seed_cert_card k).trans (Finset.card_le_card hsub)
      simp at this
    exact ⟨copyVertex i w, Finset.mem_map.mpr ⟨w, hw, rfl⟩, by subst v; trivial,
      fun h => hwu ((copyEmbedding i).injective h)⟩
  · obtain ⟨x, rfl, hxu⟩ := (adjacent_copy hc i u).mp huv
    have hx : x ∉ seedCert k := fun h => hv (Finset.mem_map.mpr ⟨x, h, rfl⟩)
    obtain ⟨w, hw, hxw, hwu⟩ := (seed_cert_fort k).2 x hx u huSeed hxu
    exact ⟨copyVertex i w, Finset.mem_map.mpr ⟨w, hw, rfl⟩, ⟨rfl, hxw⟩,
      fun h => hwu ((copyEmbedding i).injective h)⟩

private def leafFort (n : ℕ) : Finset (ConeVertex n) := {leaf false, leaf true}

private theorem leaf_fort (n : ℕ) : mojallal62Fort (coneGraph n) (leafFort n) := by
  refine ⟨⟨leaf false, by simp [leafFort]⟩, ?_⟩
  intro v _ u hu huv
  rcases Finset.mem_insert.mp hu with rfl | hu
  · have hc := (adjacent_leaf v false).mp huv
    exact ⟨leaf true, by simp [leafFort], (adjacent_leaf v true).mpr hc, by simp [leaf]⟩
  · have he := Finset.mem_singleton.mp hu
    subst u
    have hc := (adjacent_leaf v true).mp huv
    exact ⟨leaf false, by simp [leafFort], (adjacent_leaf v false).mpr hc, by simp [leaf]⟩

private noncomputable def copyTrace {n : ℕ} (F : Finset (ConeVertex n)) (i : Fin n) :
    Finset (Fin 11) := by
  classical
  exact Finset.univ.filter (fun u => copyVertex i u ∈ F)

private theorem mem_copyTrace {n : ℕ} (F : Finset (ConeVertex n)) (i : Fin n) (u : Fin 11) :
    u ∈ copyTrace F i ↔ copyVertex i u ∈ F := by
  classical
  simp [copyTrace]

private theorem trace_fort {n : ℕ} {F : Finset (ConeVertex n)}
    (hF : mojallal62Fort (coneGraph n) F) (hc : none ∉ F) (i : Fin n)
    (hi : (copyTrace F i).Nonempty) : mojallal62Fort seedGraph (copyTrace F i) := by
  refine ⟨hi, fun v hv u hu huv => ?_⟩
  obtain ⟨y, hy, hvy, hyu⟩ := hF.2 (copyVertex i v)
    (fun h => hv ((mem_copyTrace F i v).mpr h)) (copyVertex i u)
    ((mem_copyTrace F i u).mp hu) (show (coneGraph n).Adj (copyVertex i v) (copyVertex i u) from ⟨rfl, huv⟩)
  have hyc : y ≠ none := by rintro rfl; exact hc hy
  obtain ⟨w, rfl, hvw⟩ := (adjacent_copy hyc i v).mp hvy.symm
  exact ⟨w, (mem_copyTrace F i w).mpr hy, hvw.symm, fun e => hyu (congrArg _ e)⟩

/-- Every fort uses the first leaf or has a fort as its trace on a copy. -/
private def fortUses {n : ℕ} (F : Finset (ConeVertex n)) : Option (Fin n) → Prop
  | none => leaf false ∈ F
  | some i => mojallal62Fort seedGraph (copyTrace F i)

private theorem exists_use {n : ℕ} {F : Finset (ConeVertex n)}
    (hF : mojallal62Fort (coneGraph n) F) : ∃ tag, fortUses F tag := by
  classical
  by_cases hfalse : leaf false ∈ F
  · exact ⟨none, hfalse⟩
  have hc : none ∉ F := by
    intro h
    obtain ⟨w, _, hw, hne⟩ := hF.2 (leaf false) hfalse none h trivial
    exact hne ((adjacent_leaf w false).mp hw.symm)
  by_cases hcopy : ∃ i, (copyTrace F i).Nonempty
  · obtain ⟨i, hi⟩ := hcopy
    exact ⟨some i, trace_fort hF hc i hi⟩
  · have hUnique (v : ConeVertex n) (hv : v ∈ F) : v = leaf true := by
      rcases v with _ | (b | ⟨i, u⟩)
      · exact (hc hv).elim
      · cases b
        · exact (hfalse hv).elim
        · rfl
      · exact (hcopy ⟨i, u, (mem_copyTrace F i u).mpr hv⟩).elim
    obtain ⟨v, hv⟩ := hF.1
    have ht : leaf true ∈ F := hUnique v hv ▸ hv
    obtain ⟨w, hw, _, hne⟩ := hF.2 none hc (leaf true) ht trivial
    exact (hne (hUnique w hw)).elim

private theorem uses_not_disjoint {n : ℕ} {F H : Finset (ConeVertex n)}
    {tag : Option (Fin n)} (hF : fortUses F tag) (hH : fortUses H tag) :
    ¬ Disjoint F H := by
  intro hd
  cases tag with
  | none => exact Finset.disjoint_left.mp hd hF hH
  | some i =>
    apply seed_intersect _ _ hF hH
    exact Finset.disjoint_left.mpr fun {v} hv hu =>
      Finset.disjoint_left.mp hd ((mem_copyTrace F i v).mp hv) ((mem_copyTrace H i v).mp hu)

private theorem cone_fortNumber_le (n : ℕ) : mojallal62FortNumber (coneGraph n) ≤ n + 1 := by
  classical
  unfold mojallal62FortNumber
  apply csSup_le
  · exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  intro k hk
  obtain ⟨F, hF, hd⟩ := hk
  choose label hlabel using fun i => exists_use (hF i)
  have hi : Function.Injective label := by
    intro i j hij
    by_contra hne
    exact uses_not_disjoint (hlabel i) (hij ▸ hlabel j) (hd hne)
  simpa using Fintype.card_le_of_injective label hi

private def startsInCopy {n : ℕ} (p : Fin n × Bool) : ConeVertex n :=
  copyVertex p.1 (if p.2 then 9 else 3)

private def starts (n : ℕ) : Finset (ConeVertex n) :=
  insert (leaf false) (Finset.univ.image startsInCopy)

private theorem starts_hits {n : ℕ} {F : Finset (ConeVertex n)}
    (hF : mojallal62Fort (coneGraph n) F) : ∃ v ∈ F, v ∈ starts n := by
  obtain ⟨tag, ht⟩ := exists_use hF
  cases tag with
  | none => exact ⟨leaf false, ht, Finset.mem_insert_self _ _⟩
  | some i =>
    rcases seed_hits _ ht with h | h
    · exact ⟨copyVertex i 9, (mem_copyTrace F i 9).mp h,
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, true), Finset.mem_univ _, rfl⟩)⟩
    · exact ⟨copyVertex i 3, (mem_copyTrace F i 3).mp h,
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, false), Finset.mem_univ _, rfl⟩)⟩

private theorem cone_zeroForcing_le (n : ℕ) : mojallal62ZeroForcing (coneGraph n) ≤ 2 * n + 1 := by
  have hle : mojallal62ZeroForcing (coneGraph n) ≤ (starts n).card := by
    unfold mojallal62ZeroForcing
    exact Nat.sInf_le ⟨starts n, rfl, fun _ => starts_hits⟩
  apply hle.trans
  calc
    (starts n).card ≤ (Finset.univ.image (startsInCopy (n := n))).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ (Finset.univ : Finset (Fin n × Bool)).card + 1 :=
      Nat.add_le_add_right Finset.card_image_le _
    _ = 2 * n + 1 := by simp [Fintype.card_prod, Nat.mul_comm]

private theorem fractional_le_zeroForcing {V : Type} [Fintype V] (G : SimpleGraph V) :
    mojallal62Fractional G ≤ (mojallal62ZeroForcing G : ℝ) := by
  classical
  have hExists : {k | ∃ B : Finset V, B.card = k ∧
      ∀ F, mojallal62Fort G F → ∃ v ∈ F, v ∈ B}.Nonempty := by
    refine ⟨Finset.univ.card, Finset.univ, rfl, ?_⟩
    intro F hF
    obtain ⟨v, hv⟩ := hF.1
    exact ⟨v, hv, Finset.mem_univ v⟩
  obtain ⟨B, hcard, hB⟩ := Nat.sInf_mem hExists
  unfold mojallal62Fractional
  refine csInf_le ⟨0, ?_⟩ ?_
  · rintro t ⟨w, hw, _, rfl⟩
    exact Finset.sum_nonneg fun v _ => hw v
  · let w (v : V) : ℝ := if v ∈ B then 1 else 0
    have hw (v : V) : 0 ≤ w v := by simp [w, apply_ite]
    refine ⟨w, hw, ?_, ?_⟩
    · intro F hF
      obtain ⟨v, hv, hvB⟩ := hB F hF
      exact (show (1 : ℝ) = w v by simp [w, hvB]).le.trans
        (Finset.single_le_sum (fun u _ => hw u) hv)
    · change (B.card = mojallal62ZeroForcing G) at hcard
      rw [← hcard]
      simp [w]

private theorem seed_copy_weight (w : Fin 11 → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hCert : ∀ j, 1 ≤ ∑ v ∈ seedCert j, w v) :
    2 ≤ ∑ v, w v := by
  classical
  have hLower : (4 : ℝ) ≤ ∑ j, ∑ v ∈ seedCert j, w v := by
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
      (fun j _ => hCert j))
  have hUpper : (∑ j, ∑ v ∈ seedCert j, w v) ≤ 2 * ∑ v, w v := calc
    (∑ j, ∑ v ∈ seedCert j, w v) =
        ∑ j : Fin 4, ∑ v : Fin 11, if v ∈ seedCert j then w v else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ v : Fin 11, ∑ j : Fin 4, if v ∈ seedCert j then w v else 0 := Finset.sum_comm
    _ ≤ ∑ v : Fin 11, 2 * w v := by
      apply Finset.sum_le_sum
      intro v _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast seed_cert_load v) (hw v)
    _ = 2 * ∑ v, w v := (Finset.mul_sum _ _ _).symm
  linarith

private theorem cone_fractional_ge (n : ℕ) :
    (2 * (n : ℝ) + 1) ≤ mojallal62Fractional (coneGraph n) := by
  classical
  unfold mojallal62Fractional
  apply le_csInf
  · refine ⟨∑ _ : ConeVertex n, (1 : ℝ), fun _ => 1, fun _ => zero_le_one, ?_, rfl⟩
    intro F hF
    obtain ⟨v, hv⟩ := hF.1
    exact Finset.single_le_sum (fun _ _ => zero_le_one) hv
  · rintro t ⟨w, hw, hF, rfl⟩
    have hleaf := hF (leafFort n) (leaf_fort n)
    have hLeafSum : 1 ≤ ∑ b : Bool, w (leaf b) := by
      simpa [leafFort, Fintype.sum_bool, leaf, add_comm] using hleaf
    have hCopies : ∀ i : Fin n, 2 ≤ ∑ v, w (copyVertex i v) := by
      intro i
      apply seed_copy_weight _ (fun v => hw (copyVertex i v))
      intro j
      simpa only [copyFort, Finset.sum_map, copyEmbedding_apply] using hF (copyFort i j) (copy_fort i j)
    have hCopiesSum : 2 * (n : ℝ) ≤ ∑ i : Fin n, ∑ v, w (copyVertex i v) := by
      simpa [mul_comm] using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
        (fun i _ => hCopies i))
    have hDecompose : (∑ x : ConeVertex n, w x) =
        w none + (∑ b : Bool, w (leaf b)) + ∑ i : Fin n, ∑ v, w (copyVertex i v) := by
      simp [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, leaf, copyVertex,
        add_assoc]
    rw [hDecompose]
    linarith [hw none]

theorem wishpool_solution : wishpool_target_prop := by
  intro L
  obtain ⟨n, hn⟩ := exists_nat_gt L
  have hZ := cone_zeroForcing_le n
  have hZreal : (mojallal62ZeroForcing (coneGraph n) : ℝ) ≤ 2 * (n : ℝ) + 1 := by
    exact_mod_cast hZ
  have hFrac := cone_fractional_ge n
  have hLe := fractional_le_zeroForcing (coneGraph n)
  have hFt : (mojallal62FortNumber (coneGraph n) : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast cone_fortNumber_le n
  refine ⟨ConeVertex n, inferInstance, coneGraph n, cone_connected n, ?_, ?_⟩
  · linarith
  · linarith
