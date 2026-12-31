import Catalogue.Properties.LargeReeGroupsWords

/-! The relation `(ab)^5 = 1` of the words for `{}^2F_4(q)`, checked on the basis vectors `e_{13}` to
`e_{25}` through the vectors `u_k = (ab)^{5-k} e_j` modulo `2`. -/

namespace Catalogue.Properties.LargeReeGroupsChain1

open Catalogue.Properties.ChevalleyRootElements Catalogue.Properties.ExceptionalAutomorphisms
  Catalogue.Properties.ChevalleyRootElementsChain Catalogue.SimpleGroupsData
  Catalogue.Properties.LargeReeGroupsWords

theorem s_0_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 13).getD 1 []) ((vecs 13).getD 0 []) = true := by decide +kernel

theorem s_0_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 13).getD 2 []) ((vecs 13).getD 1 []) = true := by decide +kernel

theorem s_0_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 13).getD 3 []) ((vecs 13).getD 2 []) = true := by decide +kernel

theorem s_0_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 13).getD 4 []) ((vecs 13).getD 3 []) = true := by decide +kernel

theorem s_0_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 13).getD 5 []) ((vecs 13).getD 4 []) = true := by decide +kernel

theorem s_1_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 14).getD 1 []) ((vecs 14).getD 0 []) = true := by decide +kernel

theorem s_1_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 14).getD 2 []) ((vecs 14).getD 1 []) = true := by decide +kernel

theorem s_1_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 14).getD 3 []) ((vecs 14).getD 2 []) = true := by decide +kernel

theorem s_1_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 14).getD 4 []) ((vecs 14).getD 3 []) = true := by decide +kernel

theorem s_1_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 14).getD 5 []) ((vecs 14).getD 4 []) = true := by decide +kernel

theorem s_2_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 15).getD 1 []) ((vecs 15).getD 0 []) = true := by decide +kernel

theorem s_2_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 15).getD 2 []) ((vecs 15).getD 1 []) = true := by decide +kernel

theorem s_2_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 15).getD 3 []) ((vecs 15).getD 2 []) = true := by decide +kernel

theorem s_2_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 15).getD 4 []) ((vecs 15).getD 3 []) = true := by decide +kernel

theorem s_2_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 15).getD 5 []) ((vecs 15).getD 4 []) = true := by decide +kernel

theorem s_3_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 16).getD 1 []) ((vecs 16).getD 0 []) = true := by decide +kernel

theorem s_3_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 16).getD 2 []) ((vecs 16).getD 1 []) = true := by decide +kernel

theorem s_3_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 16).getD 3 []) ((vecs 16).getD 2 []) = true := by decide +kernel

theorem s_3_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 16).getD 4 []) ((vecs 16).getD 3 []) = true := by decide +kernel

theorem s_3_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 16).getD 5 []) ((vecs 16).getD 4 []) = true := by decide +kernel

theorem s_4_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 17).getD 1 []) ((vecs 17).getD 0 []) = true := by decide +kernel

theorem s_4_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 17).getD 2 []) ((vecs 17).getD 1 []) = true := by decide +kernel

theorem s_4_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 17).getD 3 []) ((vecs 17).getD 2 []) = true := by decide +kernel

theorem s_4_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 17).getD 4 []) ((vecs 17).getD 3 []) = true := by decide +kernel

theorem s_4_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 17).getD 5 []) ((vecs 17).getD 4 []) = true := by decide +kernel

theorem s_5_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 18).getD 1 []) ((vecs 18).getD 0 []) = true := by decide +kernel

theorem s_5_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 18).getD 2 []) ((vecs 18).getD 1 []) = true := by decide +kernel

theorem s_5_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 18).getD 3 []) ((vecs 18).getD 2 []) = true := by decide +kernel

theorem s_5_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 18).getD 4 []) ((vecs 18).getD 3 []) = true := by decide +kernel

theorem s_5_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 18).getD 5 []) ((vecs 18).getD 4 []) = true := by decide +kernel

theorem s_6_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 19).getD 1 []) ((vecs 19).getD 0 []) = true := by decide +kernel

theorem s_6_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 19).getD 2 []) ((vecs 19).getD 1 []) = true := by decide +kernel

theorem s_6_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 19).getD 3 []) ((vecs 19).getD 2 []) = true := by decide +kernel

theorem s_6_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 19).getD 4 []) ((vecs 19).getD 3 []) = true := by decide +kernel

theorem s_6_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 19).getD 5 []) ((vecs 19).getD 4 []) = true := by decide +kernel

theorem s_7_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 20).getD 1 []) ((vecs 20).getD 0 []) = true := by decide +kernel

theorem s_7_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 20).getD 2 []) ((vecs 20).getD 1 []) = true := by decide +kernel

theorem s_7_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 20).getD 3 []) ((vecs 20).getD 2 []) = true := by decide +kernel

theorem s_7_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 20).getD 4 []) ((vecs 20).getD 3 []) = true := by decide +kernel

theorem s_7_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 20).getD 5 []) ((vecs 20).getD 4 []) = true := by decide +kernel

theorem s_8_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 21).getD 1 []) ((vecs 21).getD 0 []) = true := by decide +kernel

theorem s_8_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 21).getD 2 []) ((vecs 21).getD 1 []) = true := by decide +kernel

theorem s_8_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 21).getD 3 []) ((vecs 21).getD 2 []) = true := by decide +kernel

theorem s_8_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 21).getD 4 []) ((vecs 21).getD 3 []) = true := by decide +kernel

theorem s_8_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 21).getD 5 []) ((vecs 21).getD 4 []) = true := by decide +kernel

theorem s_9_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 22).getD 1 []) ((vecs 22).getD 0 []) = true := by decide +kernel

theorem s_9_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 22).getD 2 []) ((vecs 22).getD 1 []) = true := by decide +kernel

theorem s_9_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 22).getD 3 []) ((vecs 22).getD 2 []) = true := by decide +kernel

theorem s_9_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 22).getD 4 []) ((vecs 22).getD 3 []) = true := by decide +kernel

theorem s_9_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 22).getD 5 []) ((vecs 22).getD 4 []) = true := by decide +kernel

theorem s_10_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 23).getD 1 []) ((vecs 23).getD 0 []) = true := by decide +kernel

theorem s_10_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 23).getD 2 []) ((vecs 23).getD 1 []) = true := by decide +kernel

theorem s_10_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 23).getD 3 []) ((vecs 23).getD 2 []) = true := by decide +kernel

theorem s_10_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 23).getD 4 []) ((vecs 23).getD 3 []) = true := by decide +kernel

theorem s_10_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 23).getD 5 []) ((vecs 23).getD 4 []) = true := by decide +kernel

theorem s_11_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 24).getD 1 []) ((vecs 24).getD 0 []) = true := by decide +kernel

theorem s_11_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 24).getD 2 []) ((vecs 24).getD 1 []) = true := by decide +kernel

theorem s_11_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 24).getD 3 []) ((vecs 24).getD 2 []) = true := by decide +kernel

theorem s_11_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 24).getD 4 []) ((vecs 24).getD 3 []) = true := by decide +kernel

theorem s_11_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 24).getD 5 []) ((vecs 24).getD 4 []) = true := by decide +kernel

theorem s_12_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 25).getD 1 []) ((vecs 25).getD 0 []) = true := by decide +kernel

theorem s_12_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 25).getD 2 []) ((vecs 25).getD 1 []) = true := by decide +kernel

theorem s_12_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 25).getD 3 []) ((vecs 25).getD 2 []) = true := by decide +kernel

theorem s_12_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 25).getD 4 []) ((vecs 25).getD 3 []) = true := by decide +kernel

theorem s_12_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 25).getD 5 []) ((vecs 25).getD 4 []) = true := by decide +kernel

/-- Each segment `ab` maps `u_{k+1}` to `u_k` for the basis vectors `e_{13}` to `e_{25}`. -/
theorem chain : ∀ j < 13, ∀ k < segs.length, stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2
    (segs.getD k []) ((vecs (13 * 1 + j)).getD (k + 1) []) ((vecs (13 * 1 + j)).getD k []) = true := by
  intro j hj k hk
  have hk' : k < 5 := by simpa [segs] using hk
  match j, hj, k, hk' with
  | 0, _, 0, _ => exact s_0_0
  | 0, _, 1, _ => exact s_0_1
  | 0, _, 2, _ => exact s_0_2
  | 0, _, 3, _ => exact s_0_3
  | 0, _, 4, _ => exact s_0_4
  | 1, _, 0, _ => exact s_1_0
  | 1, _, 1, _ => exact s_1_1
  | 1, _, 2, _ => exact s_1_2
  | 1, _, 3, _ => exact s_1_3
  | 1, _, 4, _ => exact s_1_4
  | 2, _, 0, _ => exact s_2_0
  | 2, _, 1, _ => exact s_2_1
  | 2, _, 2, _ => exact s_2_2
  | 2, _, 3, _ => exact s_2_3
  | 2, _, 4, _ => exact s_2_4
  | 3, _, 0, _ => exact s_3_0
  | 3, _, 1, _ => exact s_3_1
  | 3, _, 2, _ => exact s_3_2
  | 3, _, 3, _ => exact s_3_3
  | 3, _, 4, _ => exact s_3_4
  | 4, _, 0, _ => exact s_4_0
  | 4, _, 1, _ => exact s_4_1
  | 4, _, 2, _ => exact s_4_2
  | 4, _, 3, _ => exact s_4_3
  | 4, _, 4, _ => exact s_4_4
  | 5, _, 0, _ => exact s_5_0
  | 5, _, 1, _ => exact s_5_1
  | 5, _, 2, _ => exact s_5_2
  | 5, _, 3, _ => exact s_5_3
  | 5, _, 4, _ => exact s_5_4
  | 6, _, 0, _ => exact s_6_0
  | 6, _, 1, _ => exact s_6_1
  | 6, _, 2, _ => exact s_6_2
  | 6, _, 3, _ => exact s_6_3
  | 6, _, 4, _ => exact s_6_4
  | 7, _, 0, _ => exact s_7_0
  | 7, _, 1, _ => exact s_7_1
  | 7, _, 2, _ => exact s_7_2
  | 7, _, 3, _ => exact s_7_3
  | 7, _, 4, _ => exact s_7_4
  | 8, _, 0, _ => exact s_8_0
  | 8, _, 1, _ => exact s_8_1
  | 8, _, 2, _ => exact s_8_2
  | 8, _, 3, _ => exact s_8_3
  | 8, _, 4, _ => exact s_8_4
  | 9, _, 0, _ => exact s_9_0
  | 9, _, 1, _ => exact s_9_1
  | 9, _, 2, _ => exact s_9_2
  | 9, _, 3, _ => exact s_9_3
  | 9, _, 4, _ => exact s_9_4
  | 10, _, 0, _ => exact s_10_0
  | 10, _, 1, _ => exact s_10_1
  | 10, _, 2, _ => exact s_10_2
  | 10, _, 3, _ => exact s_10_3
  | 10, _, 4, _ => exact s_10_4
  | 11, _, 0, _ => exact s_11_0
  | 11, _, 1, _ => exact s_11_1
  | 11, _, 2, _ => exact s_11_2
  | 11, _, 3, _ => exact s_11_3
  | 11, _, 4, _ => exact s_11_4
  | 12, _, 0, _ => exact s_12_0
  | 12, _, 1, _ => exact s_12_1
  | 12, _, 2, _ => exact s_12_2
  | 12, _, 3, _ => exact s_12_3
  | 12, _, 4, _ => exact s_12_4
  | j + 13, h, _, _ => exact absurd h (by omega)
  | _, _, k + 5, h => exact absurd h (by omega)

end Catalogue.Properties.LargeReeGroupsChain1
